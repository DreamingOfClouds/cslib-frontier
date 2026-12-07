"""Tests for scripts/cache/setup-gcs.sh, run against a `gcloud` that only records its calls."""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
SCRIPT = REPO / "scripts/cache/setup-gcs.sh"
FAKE_GCLOUD = r"""#!/usr/bin/env bash
# Nothing exists yet, so every step creates its resources.
printf 'gcloud %s\n' "$*" >> "$FAKE_LOG"
for arg in "$@"; do
  case "$arg" in --policy-from-file=*|--lifecycle-file=*) cat "${arg#*=}" >> "$FAKE_LOG" ;; esac
done
case "$*" in
  *"projects describe"*"--format"*) echo 123456789 ;;
  *describe*) exit 1 ;;
  *"channels list"*) ;;
  *"channels create"*) echo "projects/p/notificationChannels/$1$4" ;;
esac
exit 0
"""


@unittest.skipUnless(os.name == "posix" and shutil.which("bash"), "needs bash")
class SetupTests(unittest.TestCase):
    def run_setup(self, *steps: str, **settings: str) -> tuple[str, str]:
        with tempfile.TemporaryDirectory() as directory:
            fake = Path(directory) / "gcloud"
            fake.write_text(FAKE_GCLOUD)
            fake.chmod(0o755)
            log = Path(directory) / "log"
            env = {key: value for key, value in os.environ.items()
                   if key not in {"PROFILE", "BUCKET", "REGION", "BUDGET_USD", "EGRESS_ALERT_GB"}}
            env.update(PATH=directory + os.pathsep + env["PATH"], FAKE_LOG=str(log),
                       PROJECT="proj", BILLING_ACCOUNT="billing", ALERT_EMAIL="a@example.com",
                       **settings)
            result = subprocess.run(["bash", str(SCRIPT), *steps], env=env, capture_output=True,
                                    text=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            return (log.read_text() if log.exists() else ""), result.stdout

    def test_main_profile_keeps_its_names_and_condition(self) -> None:
        log, printed = self.run_setup()
        for expected in (
                "storage buckets create gs://complexitylib-lake-cache ",
                '"age":180',
                "workload-identity-pools create github ",
                "providers create-oidc complexitylib ",
                "assertion.ref == 'refs/heads/main' && assertion.event_name == 'push'",
                "service-accounts create lake-cache-writer ",
                "workloadIdentityPools/github/attribute.repository_id/1420662136",
                "pubsub topics create lake-cache-limits ",
                "functions deploy lake-cache-kill-switch ",
                "--trigger-topic=lake-cache-limits ",
                "--display-name=Cache kill switch ",
                '"displayName": "Remote cache egress above 20 GB per hour"',
                '"thresholdValue": 20000000000'):
            self.assertIn(expected, log)
        self.assertNotIn("bump", log)
        self.assertIn('gh variable set LAKE_CACHE_BUCKET --repo cslib-community/cslib-frontier '
                      '--body "complexitylib-lake-cache"', printed)
        self.assertNotIn("BUMP_CACHE", printed)

    def test_bump_profile_shares_nothing_that_can_write_or_close_the_main_bucket(self) -> None:
        log, printed = self.run_setup(PROFILE="bump")
        for expected in (
                "storage buckets create gs://complexitylib-bump-cache --project=proj ",
                '"age":30',
                "workload-identity-pools create github-bump ",
                "providers create-oidc bump-next --project=proj --location=global "
                "--workload-identity-pool=github-bump ",
                "assertion.repository_id == '1420662136' && "
                "assertion.ref == 'refs/heads/bump/next' && "
                "assertion.event_name == 'workflow_dispatch'",
                "service-accounts create bump-cache-writer ",
                "workloadIdentityPools/github-bump/attribute.repository_id/1420662136",
                "pubsub topics create bump-cache-limits ",
                "functions deploy bump-cache-kill-switch --project=proj",
                "--display-name=Bump cache kill switch "
                "--channel-labels=topic=projects/proj/topics/bump-cache-limits",
                'resource.labels.bucket_name = \\"complexitylib-bump-cache\\"',
                '"thresholdValue": 10000000000'):
            self.assertIn(expected, log)
        # No project, billing or budget step, and nothing granted on or to the main bucket,
        # its writer, its identity pool or its kill switch.
        for forbidden in ("projects create", "billing ", "complexitylib-lake-cache",
                          "lake-cache-writer", "lake-cache-kill-switch", "refs/heads/main",
                          "pubsub topics create lake-cache-limits",
                          "pubsub topics add-iam-policy-binding lake-cache-limits"):
            self.assertNotIn(forbidden, log)
        self.assertIsNone(re.search(r"workload-identity-pool(s create|=)\s*github(\s|$)", log,
                                    re.M))
        # The one use of the main topic: a second switch that closes the *bump* bucket on it.
        main_topic = [line for line in log.splitlines() if "lake-cache-limits" in line]
        self.assertEqual(len(main_topic), 1)
        self.assertIn("functions deploy bump-cache-kill-switch-budget ", main_topic[0])
        self.assertIn("--set-env-vars=BUCKET=complexitylib-bump-cache ", main_topic[0])
        # Every function, role binding and public grant names the bump bucket.
        for line in log.splitlines():
            if "BUCKET=" in line or "buckets add-iam-policy-binding" in line:
                self.assertIn("complexitylib-bump-cache", line)
        for name in ("BUMP_CACHE_BUCKET", "BUMP_CACHE_SERVICE_ACCOUNT", "BUMP_CACHE_WIF_PROVIDER"):
            self.assertIn(f"gh variable set {name} ", printed)
        self.assertIn("workloadIdentityPools/github-bump/providers/bump-next", printed)
        self.assertNotIn("LAKE_CACHE", printed)

    def test_steps_and_settings_can_be_chosen(self) -> None:
        log, _ = self.run_setup("alert", PROFILE="bump", EGRESS_ALERT_GB="3", BUCKET="other-bump")
        self.assertIn('"thresholdValue": 3000000000', log)
        self.assertIn('bucket_name = \\"other-bump\\"', log)
        self.assertNotIn("functions deploy", log)

    def test_unknown_profile_runs_nothing(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                ["bash", str(SCRIPT)], capture_output=True, text=True, timeout=60,
                env={**os.environ, "PROJECT": "proj", "PROFILE": "other",
                     "PATH": directory + os.pathsep + os.environ["PATH"]})
        self.assertEqual(result.returncode, 2)
        self.assertIn("PROFILE must be main or bump", result.stderr)


if __name__ == "__main__":
    unittest.main()
