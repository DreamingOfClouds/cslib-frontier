"""Offline tests for scripts/land_bump.py."""

from __future__ import annotations

import contextlib
import datetime
import io
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import land_bump  # noqa: E402
import queue_freeze  # noqa: E402
import queue_pr  # noqa: E402
from test_queue_pr import SHA, check_run, pr  # noqa: E402

NOW = datetime.datetime(2026, 12, 7, 12, 0, tzinfo=datetime.timezone.utc)
BASE = "b" * 40
APPROVE = f"**APPROVE** at {SHA} by rev-1"
REQUEST = f"LAND-DIRECT head={SHA} by=maintainer reason=land the bump from a local build"
FREEZE = queue_freeze.Freeze(12, True, "bump", NOW.replace(hour=18), "bump", "u", frozenset())


def post(body: str, posted: str = "2026-12-07T11:00:00Z", author: str = "alice",
         writer: bool = True) -> queue_pr.ReviewPost:
    return queue_pr.ReviewPost(f"https://example.test/{posted}", posted, body, author, writer)


class LandRequestTests(unittest.TestCase):
    def test_counts_only_for_this_head_from_a_maintaining_role(self) -> None:
        roles = {"alice": "admin", "mo": "maintain", "bob": "write"}
        for name, body, author, found in (
                ("admin", REQUEST, "alice", True),
                ("maintain", f"Please land it.\n\n{REQUEST}", "mo", True),
                ("write role", REQUEST, "bob", False),
                ("unknown account", REQUEST, "eve", False),
                ("another head", REQUEST.replace(SHA, "c" * 40), "alice", False),
                ("fenced", f"```\n{REQUEST}\n```", "alice", False),
                ("no reason", f"LAND-DIRECT head={SHA} by=maintainer reason=", "alice", False)):
            with self.subTest(name):
                result = land_bump.land_request([post(body, author=author)], SHA, roles)
                self.assertEqual(result is not None, found)


class PreconditionTests(unittest.TestCase):
    def check(self, posts, *, freezes=(FREEZE,), roles="admin", **fields):
        with patch.object(queue_pr, "fetch_pr",
                          return_value=pr(check_run(), queueDepth=0, **fields)), \
             patch.object(queue_pr, "fetch_review_posts", return_value=list(posts)), \
             patch.object(queue_pr, "changes_library", return_value=False), \
             patch.object(land_bump, "role", return_value=roles) as role, \
             patch.object(queue_freeze, "active_freezes", return_value=list(freezes)):
            try:
                return land_bump.preconditions("o", "r", 12, SHA, NOW), role
            except land_bump.Refused as refused:
                return str(refused), role

    def test_everything_in_place(self) -> None:
        (request, depth), role = self.check([post(APPROVE), post(REQUEST)])
        self.assertEqual((request.body, depth), (REQUEST, 0))
        role.assert_called_once_with("o", "r", "alice")  # only accounts that posted the line

    def test_each_missing_condition_is_named(self) -> None:
        ready = [post(APPROVE), post(REQUEST)]
        hold = post("HOLD owner=x until=2026-12-08T00:00Z reason=wait", "2026-12-07T11:30:00Z")
        for name, kwargs, text in (
                ("no approval", {"posts": [post(REQUEST)]}, "no **APPROVE** at"),
                ("approval without write access",
                 {"posts": [post(APPROVE, writer=False), post(REQUEST)]}, "write access"),
                ("no request", {"posts": [post(APPROVE)]}, "no `LAND-DIRECT head="),
                ("request from a write role", {"posts": ready, "roles": "write"},
                 "no `LAND-DIRECT head="),
                ("no freeze", {"posts": ready, "freezes": ()}, "does not hold a queue freeze"),
                ("freeze held elsewhere", {"posts": ready, "freezes": (FREEZE._replace(holder=9),)},
                 "does not hold a queue freeze"),
                ("hold", {"posts": ready + [hold]}, "HOLD owner=x"),
                ("draft", {"posts": ready, "isDraft": True}, "it is a draft"),
                ("stacked", {"posts": ready, "baseRefName": "lower"}, "based on `lower`"),
                ("queued", {"posts": ready, "mergeQueueEntry": {"position": 1, "state": "QUEUED"}},
                 "in the merge queue"),
                ("moved head", {"posts": ready, "headRefOid": "c" * 40}, "its head is"),
                ("closed", {"posts": ready, "state": "MERGED"}, "is merged")):
            with self.subTest(name):
                posts = kwargs.pop("posts")
                result, _ = self.check(posts, **kwargs)
                self.assertIsInstance(result, str, name)
                self.assertIn(text, result)

    def test_failed_pr_checks_do_not_block(self) -> None:
        # The local build replaces the PR's cold required check.
        with patch.object(queue_pr, "fetch_pr", return_value=pr(
                check_run(conclusion="FAILURE"), queueDepth=0)), \
             patch.object(queue_pr, "fetch_review_posts",
                          return_value=[post(APPROVE), post(REQUEST)]), \
             patch.object(queue_pr, "changes_library", return_value=False), \
             patch.object(land_bump, "role", return_value="admin"), \
             patch.object(queue_freeze, "active_freezes", return_value=[FREEZE]):
            self.assertEqual(land_bump.preconditions("o", "r", 12, SHA, NOW)[1], 0)


class TreeTests(unittest.TestCase):
    """`prepare_tree` against real repositories; its network fetch is skipped."""

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name) / "repo"
        self.root.mkdir()
        self.git("init", "--quiet", "--initial-branch=main")
        self.write("a.txt", "one\n")
        self.base0 = self.commit("base")
        self.git("checkout", "--quiet", "-b", "bump")
        self.write("pin.txt", "new pin\n")
        self.head = self.commit("bump")
        self.git("checkout", "--quiet", "main")
        self.write("b.txt", "later on main\n")
        self.base1 = self.commit("main moves")
        self.tree = pathlib.Path(self.tmp.name) / "tree"
        real = land_bump.git
        patcher = patch.object(land_bump, "git", side_effect=lambda *a, cwd: (
            "" if a[0] == "fetch" else real(*a, cwd=cwd)))
        patcher.start()
        self.addCleanup(patcher.stop)

    def git(self, *args: str, cwd: pathlib.Path | None = None) -> str:
        return subprocess.run(
            ["git", "-c", "user.name=t", "-c", "user.email=t@example.test", *args],
            cwd=cwd or self.root, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, name: str, text: str) -> None:
        (self.root / name).write_text(text)

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "--quiet", "-m", message)
        return self.git("rev-parse", "HEAD")

    def prepare(self, base: str, head: str | None = None) -> str:
        return land_bump.prepare_tree(self.root, self.tree, "o", "r", 12, base, head or self.head)

    def test_the_tree_is_the_squash_of_the_head_onto_main(self) -> None:
        built = self.prepare(self.base1)
        self.assertEqual({p.name for p in self.tree.iterdir()} - {".git"},
                         {"a.txt", "b.txt", "pin.txt"})
        self.assertEqual(self.git("status", "--porcelain", cwd=self.tree), "")
        self.assertEqual(self.git("rev-parse", "HEAD^{tree}", cwd=self.tree), built)
        self.git("merge", "--quiet", "--squash", self.head)
        self.assertEqual(self.git("write-tree"), built)

    def test_its_own_tree_is_reset_and_reused_with_build_outputs_kept(self) -> None:
        self.prepare(self.base0)
        (self.tree / "build.out").write_text("untracked build output\n")
        (self.tree / "a.txt").write_text("edited by a failed check\n")
        self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "one\n")
        self.assertTrue((self.tree / "build.out").exists())
        self.assertTrue((self.tree / "b.txt").exists())

    def test_a_tree_it_did_not_create_is_refused_untouched(self) -> None:
        self.git("worktree", "add", "--quiet", "--detach", str(self.tree), self.base0)
        (self.tree / "a.txt").write_text("someone's work\n")
        with self.assertRaisesRegex(land_bump.Refused, "was not created by this script"):
            self.prepare(self.base1)
        self.assertEqual((self.tree / "a.txt").read_text(), "someone's work\n")

    def test_a_conflict_is_refused_and_leaves_the_tree_clean(self) -> None:
        self.git("checkout", "--quiet", "-b", "clash", self.base0)
        self.write("b.txt", "clashes\n")
        clash = self.commit("clash")
        self.git("checkout", "--quiet", "main")
        with self.assertRaisesRegex(land_bump.Refused, r"does not merge into `main`.*b\.txt"):
            self.prepare(self.base1, clash)
        self.assertEqual(self.git("status", "--porcelain", cwd=self.tree), "")


class LandTests(unittest.TestCase):
    def land(self, *, merge=False, mains=(BASE,), depths=(0,), check_ok=True, dirty="",
             merge_ok=True, rounds=3, drain=0):
        request = post(REQUEST)
        states = iter([(request, depth) for depth in depths] + [(request, 0)] * 10)
        shas = iter(list(mains) + [mains[-1]] * 10)
        runs: list[list[str]] = []

        def run(command, **_):
            runs.append(command)
            return subprocess.CompletedProcess(command, 0 if merge_ok else 1, "", "not allowed")

        out = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, \
             patch.object(land_bump, "preconditions", side_effect=lambda *a: next(states)), \
             patch.object(land_bump, "main_sha", side_effect=lambda *a: next(shas)), \
             patch.object(land_bump, "prepare_tree", return_value="t" * 40) as prepare, \
             patch.object(land_bump, "run_check", return_value=check_ok) as check, \
             patch.object(land_bump, "git", return_value=dirty), \
             patch.object(land_bump, "gh_json", return_value={}) as posted, \
             patch.object(land_bump.subprocess, "run", side_effect=run), \
             patch.object(land_bump.time, "sleep"), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            try:
                code = land_bump.land("o", "r", 12, SHA, root=pathlib.Path(tmp),
                                      tree=pathlib.Path(tmp) / "t", check="check {base}",
                                      drain=drain, rounds=rounds, merge=merge)
            except (land_bump.Refused, land_bump.GhError) as error:
                code = f"{type(error).__name__}: {error}"
        return code, out.getvalue(), runs, prepare, check, posted

    def test_without_merge_it_builds_and_stops(self) -> None:
        code, out, runs, prepare, check, _ = self.land()
        self.assertEqual(code, 0, out)
        self.assertEqual(runs, [])
        self.assertEqual(check.call_args.args[0], f"check {BASE}")
        self.assertEqual(prepare.call_args.args[5:], (BASE, SHA))
        self.assertIn("Ready: `check " + BASE, out)

    def test_merge_pins_the_head_and_records_what_was_built(self) -> None:
        code, out, runs, _, _, posted = self.land(merge=True, mains=(BASE, BASE, "e" * 40))
        self.assertEqual(code, 0, out)
        self.assertEqual(runs, [["gh", "pr", "merge", "12", "--repo", "o/r", "--admin",
                                 "--squash", "--match-head-commit", SHA]])
        body = posted.call_args.args[-1]
        for part in ("e" * 40, SHA, BASE, "t" * 40, "merge queue did not build"):
            self.assertIn(part, body)

    def test_a_failed_check_or_changed_tree_never_merges(self) -> None:
        for kwargs, text in (({"check_ok": False}, "failed on"),
                             ({"dirty": " M a.txt"}, "changed tracked files")):
            code, _, runs, *_ = self.land(merge=True, **kwargs)
            self.assertIn(text, code)
            self.assertEqual(runs, [])

    def test_main_moving_rebuilds_then_gives_up(self) -> None:
        other = "c" * 40
        code, out, runs, prepare, *_ = self.land(merge=True, mains=(BASE, other, other, other))
        self.assertEqual(code, 0, out)
        self.assertEqual([c.args[5] for c in prepare.call_args_list], [BASE, other])
        moving = [f"{i:040x}" for i in range(1, 9)]
        code, _, runs, *_ = self.land(merge=True, mains=moving, rounds=2)
        self.assertIn("kept moving for 2 rounds", code)
        self.assertEqual(runs, [])

    def test_a_queue_that_is_not_empty_blocks_unless_it_drains(self) -> None:
        code, _, runs, prepare, *_ = self.land(merge=True, depths=(2,))
        self.assertIn("still has 2 entries", code)
        prepare.assert_not_called()
        code, out, *_ = self.land(depths=(2, 1, 0), drain=5)
        self.assertEqual(code, 0, out)
        code, _, runs, *_ = self.land(merge=True, depths=(0, 1))
        self.assertIn("no longer empty", code)
        self.assertEqual(runs, [])

    def test_a_refused_merge_is_an_error(self) -> None:
        code, *_ = self.land(merge=True, merge_ok=False)
        self.assertIn("GhError: the merge was refused: not allowed", code)


class MainTests(unittest.TestCase):
    def test_exit_statuses(self) -> None:
        for effect, status in ((land_bump.Refused("x"), 1), (land_bump.GhError("x"), 2)):
            out = io.StringIO()
            with patch.object(land_bump, "land", side_effect=effect), \
                 contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
                self.assertEqual(land_bump.main(["12", SHA]), status)
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            land_bump.main(["12", "abc"])


if __name__ == "__main__":
    unittest.main()
