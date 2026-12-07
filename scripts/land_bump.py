#!/usr/bin/env python3
"""Land an approved pin bump from a local build, without the merge queue's cold builds.

Usage: python3 scripts/land_bump.py PR SHA [--merge] [--tree DIR] [--drain MINUTES]
                                    [--check COMMAND] [--rounds N] [--repo OWNER/NAME]

A pin bump invalidates every build cache, so the ordinary route builds it cold at least twice (its
pull-request check and its merge group), and any push restarts the first. This script replaces
those two builds by one local build of exactly what will land, then merges directly. It is the
recorded exception to "every merge to `main` goes through the merge queue" (policy/review.md,
"Landing a pin bump"), and it refuses unless all of these hold:

1. PR is open, not a draft, based on `main`, with head SHA, and SHA carries a counting
   `**APPROVE**` with no hold, foreign claim or uncleared `**REQUEST_CHANGES**`
   (`queue_pr.review_record_check`) and, when it changes the library, a review record.
2. A line `LAND-DIRECT head=SHA by=ID reason=TEXT` is in PR's comments or reviews, posted from an
   account with the admin or maintain role: the maintainer's explicit request, naming the head.
3. PR holds a queue freeze in force (`scripts/queue_freeze.py start`), so nothing else can be
   queued, and the merge queue is empty. `--drain MINUTES` waits that long for it to empty.

It then reads `main`, merges SHA into it in a detached worktree at `--tree` (default
`.worktrees/land-bump-PR` in the primary checkout; a tree this script created is reset and
reused, so a retry builds incrementally), and commits the result locally (never pushed) and runs `--check` there (default
`scripts/check.sh --base {base}`, the local form of the required check, with `{base}` replaced by
that commit of `main`). A conflict or a failing check stops the run. Afterwards it reads everything
again: if `main` moved, because an admitted fix landed, it merges and checks again, up to
`--rounds` times; any other change stops the run.

Without `--merge` it stops here and reports that the landing is ready. With `--merge` it squashes
the PR onto `main` with `gh pr merge --admin --match-head-commit SHA`, which GitHub allows only to
an account that may bypass the rules of `main`, and posts what it built and checked on the PR.
Merging ends the freeze. `main` then builds the first cache on the new pins; CI holds other Lean
builds until it is saved (scripts/ci/cold_cache_gate.py).

Run it from a trusted checkout of current `main`. Exit status: 0 when the landing is ready or
done, 1 when it is refused or the check fails, 2 on a `gh` or `git` error.
"""

from __future__ import annotations

import argparse
import datetime
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parent))
import queue_freeze  # noqa: E402
import queue_pr  # noqa: E402
from queue_pr import GhError, ReviewPost  # noqa: E402

LAND_LINE = re.compile(r"LAND-DIRECT head=([0-9a-f]{40}) by=(\S+) reason=(.*)")
# Repository roles whose LAND-DIRECT line counts. GitHub's `permission` field reports `maintain`
# as `write`, so the role is read from `role_name`.
LAND_ROLES = frozenset({"admin", "maintain"})
# `{base}` is replaced by the commit of `main` that the tree was merged into.
DEFAULT_CHECK = "scripts/check.sh --base {base}"
# A file in a worktree's Git directory that marks the tree as this script's own, so that it never
# resets a tree it did not create.
MARKER = "land-bump"
IDENTITY = ("-c", "user.name=land-bump", "-c", "user.email=land-bump@users.noreply.github.com")
POLL_SECONDS = 30


class Refused(Exception):
    """A precondition does not hold; the message says which."""


def git(*args: str, cwd: Path) -> str:
    result = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(f"git {' '.join(args)}: {result.stderr.strip() or result.stdout.strip()}")
    return result.stdout.strip()


def gh_json(*args: str) -> object:
    result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    try:
        return json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error


def role(owner: str, name: str, login: str) -> str:
    """The repository role GitHub reports for `login`; any failure is an error."""
    data = gh_json(f"repos/{owner}/{name}/collaborators/{quote(login, safe='')}/permission")
    value = data.get("role_name") if isinstance(data, dict) else None
    if not isinstance(value, str) or not value:
        raise GhError(f"GitHub returned no repository role for `{login}`")
    return value


def main_sha(owner: str, name: str) -> str:
    data = gh_json(f"repos/{owner}/{name}/git/ref/heads/main")
    sha = data.get("object", {}).get("sha") if isinstance(data, dict) else None
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise GhError("GitHub returned no commit for `main`")
    return sha


def land_request(posts: list[ReviewPost], sha: str, roles: dict[str, str]) -> ReviewPost | None:
    """The newest post with a `LAND-DIRECT head=<sha>` line from an account in `LAND_ROLES`."""
    for post in reversed(posts):
        if roles.get(post.author) not in LAND_ROLES:
            continue
        for raw in queue_pr._unfenced_lines(post.body):
            match = LAND_LINE.fullmatch(queue_pr._record_line(raw))
            if match and match[1] == sha and queue_pr._has_reason(match[3]):
                return post
    return None


def preconditions(owner: str, name: str, number: int, sha: str,
                  now: datetime.datetime) -> tuple[ReviewPost, int]:
    """Check conditions 1 to 3 of the module docstring, except the empty queue.

    Returns the post with the request and the number of entries in the merge queue. Raises
    `Refused` naming every condition that fails."""
    pr = queue_pr.fetch_pr(owner, name, number)
    problems = []
    if pr["state"] != "OPEN":
        raise Refused(f"the pull request is {pr['state'].lower()}")
    if pr["headRefOid"] != sha:
        raise Refused(f"its head is {pr['headRefOid']}, not {sha}")
    if pr["isDraft"]:
        problems.append("it is a draft")
    if pr["baseRefName"] != "main":
        problems.append(f"it is based on `{pr['baseRefName']}`, not `main`")
    if pr.get("mergeQueueEntry"):
        problems.append("it is in the merge queue; remove it first")
    posts = queue_pr.fetch_review_posts(owner, name, number)
    commits = pr["commits"]["nodes"]
    since = commits[0]["commit"]["committedDate"] if commits else ""
    refusals, _ = queue_pr.review_record_check(posts, sha, now=now, since=since)
    problems += refusals
    if not any(post.writer and (verdict := queue_pr._verdict(post)) is not None
               and verdict[0] == "APPROVE" and sha.startswith(verdict[1]) for post in posts):
        problems.append(f"no **APPROVE** at {sha[:12]} from an account with write access")
    else:
        missing, _ = queue_pr.read_record(posts, sha)
        if missing is not None and queue_pr.changes_library(owner, name, number):
            problems.append(missing)
    roles = {login: role(owner, name, login)
             for login in sorted({post.author for post in posts if post.author
                                  and "LAND-DIRECT" in post.body})}
    request = land_request(posts, sha, roles)
    if request is None:
        problems.append(
            f"no `LAND-DIRECT head={sha} by=<id> reason=<text>` line from an account with the "
            "admin or maintain role: a direct merge needs the maintainer's request for this head, "
            "recorded in the PR")
    if not queue_freeze.holds(queue_freeze.active_freezes(owner, name, now), number):
        problems.append(f"#{number} does not hold a queue freeze in force; start one with "
                        f"`python3 scripts/queue_freeze.py start {number} ...`")
    if problems:
        raise Refused("; ".join(problems))
    depth = pr.get("queueDepth")
    if not isinstance(depth, int):
        raise GhError("GitHub returned no merge-queue depth")
    return request, depth


def prepare_tree(root: Path, tree: Path, owner: str, name: str, number: int, base: str,
                 sha: str) -> str:
    """Leave `tree` a detached worktree at a local commit that squashes `sha` onto `base`.

    Returns that commit's tree, which is the tree a squash merge of `sha` onto `base` lands. The
    commit is never pushed. An existing `tree` is reused only when this function created it."""
    git("fetch", "--quiet", f"https://github.com/{owner}/{name}.git", base,
        f"refs/pull/{number}/head", cwd=root)
    if tree.exists():
        marker = Path(git("rev-parse", "--absolute-git-dir", cwd=tree)) / MARKER
        if not marker.exists():
            raise Refused(f"{tree} exists and was not created by this script; pass another "
                          "`--tree`")
        git("reset", "--quiet", "--hard", cwd=tree)
        git("checkout", "--quiet", "--detach", base, cwd=tree)
    else:
        git("worktree", "add", "--quiet", "--detach", str(tree), base, cwd=root)
        (Path(git("rev-parse", "--absolute-git-dir", cwd=tree)) / MARKER).write_text(
            "created by scripts/land_bump.py\n")
    result = subprocess.run(["git", *IDENTITY, "merge", "--no-commit", "--no-ff", "--quiet", sha],
                            cwd=tree,
                            capture_output=True, text=True)
    if result.returncode != 0:
        conflicts = git("diff", "--name-only", "--diff-filter=U", cwd=tree)
        subprocess.run(["git", "merge", "--abort"], cwd=tree, capture_output=True)
        raise Refused(f"{sha[:12]} does not merge into `main` at {base[:12]}: "
                      + (", ".join(conflicts.split()) or result.stderr.strip())
                      + "; merge `main` into the PR, have the delta reviewed and rerun")
    git(*IDENTITY, "commit", "--quiet", "--allow-empty", "--no-verify", "-m",
        f"land_bump: #{number} at {sha} onto {base}", cwd=tree)
    return git("rev-parse", "HEAD^{tree}", cwd=tree)


def run_check(command: str, tree: Path) -> bool:
    print(f"Running `{command}` in {tree} (the first run is the cold build) ...", flush=True)
    return subprocess.run(shlex.split(command), cwd=tree).returncode == 0


def land(owner: str, name: str, number: int, sha: str, *, root: Path, tree: Path, check: str,
         drain: float, rounds: int, merge: bool) -> int:
    request, depth = preconditions(owner, name, number, sha, queue_pr.utc_now())
    deadline = time.monotonic() + 60 * drain
    while depth:
        if time.monotonic() >= deadline:
            raise Refused(f"the merge queue still has {depth} "
                          f"{'entry' if depth == 1 else 'entries'}; wait for it to empty "
                          "(`--drain MINUTES`)")
        print(f"Waiting for {depth} merge-queue entries to land ...", flush=True)
        time.sleep(POLL_SECONDS)
        request, depth = preconditions(owner, name, number, sha, queue_pr.utc_now())
    print(f"Request: {request.url} (from `{request.author}`)")
    for attempt in range(1, rounds + 1):
        base = main_sha(owner, name)
        print(f"Round {attempt}: building {sha[:12]} merged into `main` at {base[:12]}.")
        built = prepare_tree(root, tree, owner, name, number, base, sha)
        command = check.replace("{base}", base)
        if not run_check(command, tree):
            raise Refused(f"`{command}` failed on {sha[:12]} merged into `main` at {base[:12]}; "
                          f"the tree is kept at {tree}")
        if git("status", "--porcelain", "--untracked-files=no", cwd=tree):
            raise Refused(f"`{command}` changed tracked files in {tree}; what it built is not "
                          "what would land")
        _, depth = preconditions(owner, name, number, sha, queue_pr.utc_now())
        if depth:
            raise Refused("the merge queue is no longer empty")
        if main_sha(owner, name) == base:
            break
        print("`main` moved during the build.")
    else:
        raise Refused(f"`main` kept moving for {rounds} rounds; admit fewer changes and rerun")
    summary = (f"`{command}` passed locally on the squash of {sha} onto `main` at {base} "
               f"(tree {built}).")
    if not merge:
        print(f"Ready: {summary}\nRerun with --merge to land it (the build is reused).")
        return 0
    result = subprocess.run(
        ["gh", "pr", "merge", str(number), "--repo", f"{owner}/{name}", "--admin", "--squash",
         "--match-head-commit", sha], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(f"the merge was refused: {result.stderr.strip() or result.stdout.strip()}")
    landed = main_sha(owner, name)
    body = (f"Landed directly as {landed} by `scripts/land_bump.py`, on the request at "
            f"{request.url}. {summary} The merge queue did not build this commit; `main`'s own "
            "build of it is the first hosted one, and CI holds other Lean builds until its cache "
            "is saved.")
    try:
        gh_json("-X", "POST", f"repos/{owner}/{name}/issues/{number}/comments", "-f",
                f"body={body}")
    except GhError as error:
        print(f"land_bump: merged, but the record was not posted ({error}); post it by hand:\n"
              f"{body}", file=sys.stderr)
    print(f"#{number} landed as {landed}. The freeze it held has ended with it.\n"
          "Queue held heads once the new cache is published: "
          f"python3 scripts/queue_status.py cache-ready {landed} <PR>@<approved-head> --wait 300")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("pr", type=int, help="the pin-bump pull request")
    parser.add_argument("sha", help="its full approved head commit")
    parser.add_argument("--merge", action="store_true",
                        help="merge after the check passes (default: stop and report)")
    parser.add_argument("--tree", type=Path, metavar="DIR",
                        help="worktree to build in (default .worktrees/land-bump-PR)")
    parser.add_argument("--drain", type=float, default=0, metavar="MINUTES",
                        help="wait this long for the merge queue to empty (default 0)")
    parser.add_argument("--check", default=DEFAULT_CHECK, metavar="COMMAND",
                        help=f"validation to run in the tree (default `{DEFAULT_CHECK}`)")
    parser.add_argument("--rounds", type=int, default=3, metavar="N",
                        help="how many times to rebuild when `main` moves (default 3)")
    parser.add_argument("--repo", default=queue_pr.REPO,
                        help=f"OWNER/NAME (default {queue_pr.REPO})")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[0-9a-f]{40}", args.sha):
        parser.error("SHA must be the full 40-character commit hash")
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    if args.rounds < 1 or not shlex.split(args.check):
        parser.error("--rounds must be at least 1 and --check a command")
    owner, name = args.repo.split("/", 1)
    try:
        common = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir",
                          cwd=queue_pr.ROOT))
        root = common.parent
        tree = (args.tree or root / ".worktrees" / f"land-bump-{args.pr}").resolve()
        return land(owner, name, args.pr, args.sha, root=root, tree=tree, check=args.check,
                    drain=args.drain, rounds=args.rounds, merge=args.merge)
    except Refused as refused:
        print(f"#{args.pr} not landed: {refused}.")
        return 1
    except GhError as error:
        print(f"land_bump: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
