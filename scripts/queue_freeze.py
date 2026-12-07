#!/usr/bin/env python3
"""Freeze the merge queue for one landing, and read the freeze.

Usage:
    python3 scripts/queue_freeze.py status [--repo OWNER/NAME]
    python3 scripts/queue_freeze.py start NUMBER --owner ID --until YYYY-MM-DDTHH:MMZ --reason TEXT
    python3 scripts/queue_freeze.py admit NUMBER PR --by ID --reason TEXT
    python3 scripts/queue_freeze.py release NUMBER --by ID --reason TEXT

A change that invalidates every build cache, such as a pin bump, cannot land while other pull
requests keep entering the merge queue: each of them is written for the old `main`, and each can
break the one cold build that the landing needs (policy/review.md, "Queue freeze"). A freeze makes
`scripts/queue_pr.py` refuse every other pull request until the landing is over.

A freeze is held by an open pull request or issue, the *holder*, that carries the label
`queue-freeze` and has, in its comments, a record line from an account with write access:

- `FREEZE owner=ID until=YYYY-MM-DDTHH:MMZ reason=TEXT` starts or renews the freeze. It is in
  force until `until`, and never longer than `FREEZE_LEASE` after it was posted; renew it with a
  fresh line.
- `FREEZE-RELEASED by=ID reason=TEXT` ends the freezes that `ID` owns. Posted from the
  maintainer's own account with `by=maintainer`, it ends every freeze on the holder.
- `FREEZE-ADMIT #N by=ID reason=TEXT` lets pull request `#N` be queued during the freeze, for a
  fix the landing needs on `main` first. A later `FREEZE-RELEASED` cancels it.

The holder itself, when it is a pull request, is never refused. Closing or merging the holder, or
removing its label, also ends the freeze, so a landed bump releases the queue without another
step. A label without a line in force freezes nothing; `status` reports it as stale.

Lines follow the review-record conventions of `scripts/queue_pr.py`: whole lines outside fenced
code blocks, counted only from accounts with write access, with ids that are labels anyone can
type. A freeze stops new entries only. Entries already in the queue keep building; the holder can
pass them with `queue_pr.py --jump`.

`status` exits 0 when no freeze is in force, 1 when one is and 2 on a `gh` error. The other
commands post the line (and set or remove the label) and exit 0, or 2 on an error.
"""

from __future__ import annotations

import argparse
import datetime
from pathlib import Path
import re
import subprocess
import sys
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
import queue_pr  # noqa: E402
from queue_pr import GhError, ReviewPost  # noqa: E402

LABEL = "queue-freeze"
LABEL_DESCRIPTION = "Holds a merge-queue freeze (scripts/queue_freeze.py)"
# The longest a single FREEZE line binds; a forgotten freeze cannot stall the queue for longer.
FREEZE_LEASE = datetime.timedelta(hours=12)
FREEZE_LINE = re.compile(rf"FREEZE owner=(\S+) until=({queue_pr.RECORD_TIME}) reason=(.*)")
RELEASE_LINE = re.compile(r"FREEZE-RELEASED by=(\S+) reason=(.*)")
ADMIT_LINE = re.compile(r"FREEZE-ADMIT #(\d+) by=(\S+) reason=(.*)")
ID = re.compile(r"[A-Za-z0-9_.-]+")


class Freeze(NamedTuple):
    """A freeze in force: who holds it, until when, and which pull requests it admits."""
    holder: int  # the labelled pull request or issue
    holder_is_pr: bool
    owner: str
    expires: datetime.datetime
    reason: str
    url: str  # the comment with the FREEZE line
    admitted: frozenset[int]


def fetch_holders(owner: str, name: str) -> list[tuple[int, bool]]:
    """The open pull requests and issues labelled `LABEL`, as `(number, is a pull request)`."""
    holders = []
    for item in queue_pr.gh_rest_items(
            f"repos/{owner}/{name}/issues?labels={LABEL}&state=open&per_page=100"):
        number = item.get("number") if isinstance(item, dict) else None
        if not isinstance(number, int) or isinstance(number, bool):
            raise GhError("GitHub returned a labelled item without its number")
        holders.append((number, "pull_request" in item))
    return sorted(holders)


def fetch_comments(owner: str, name: str, number: int) -> list[ReviewPost]:
    """The comments on pull request or issue `number`, oldest first, each marked with whether
    its account has write access."""
    found = []
    for item in queue_pr.gh_rest_items(
            f"repos/{owner}/{name}/issues/{number}/comments?per_page=100"):
        posted = item.get("created_at") if isinstance(item, dict) else None
        if not isinstance(posted, str) or not re.fullmatch(
                r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", posted):
            raise GhError("GitHub returned a comment without its time")
        user = item.get("user")
        login = user.get("login") if isinstance(user, dict) else None
        found.append((str(item.get("html_url") or f"comment {item.get('id')}"), posted,
                      item.get("body") or "", login if isinstance(login, str) else ""))
    writers = {login: queue_pr.has_write_access(owner, name, login)
               for login in sorted({login for *_, login in found if login})}
    return sorted((ReviewPost(url, posted, body, login, writers.get(login, False))
                   for url, posted, body, login in found), key=lambda post: post.posted)


def _from_maintainer(by: str, author: str) -> bool:
    return (by in queue_pr.MAINTAINER_IDS
            and author.lower() == queue_pr.MAINTAINER_LOGIN.lower())


def freeze_in_force(posts: list[ReviewPost], now: datetime.datetime
                    ) -> tuple[str, datetime.datetime, str, str, frozenset[int]] | None:
    """`(owner, expires, reason, url, admitted)` for the freeze that `posts` put in force at
    `now`, or `None`. Of several lines in force, the one that expires last is reported."""
    freezes, releases, admits = [], [], []
    for index, post in enumerate(posts):
        if not post.writer:
            continue
        for number, raw in enumerate(queue_pr._unfenced_lines(post.body)):
            line, position = queue_pr._record_line(raw), (index, number)
            if match := FREEZE_LINE.fullmatch(line):
                expires = min(queue_pr._record_time(match[2]),
                              queue_pr._posted_time(post) + FREEZE_LEASE)
                freezes.append((position, match[1], expires, match[3].strip(), post.url))
            elif match := RELEASE_LINE.fullmatch(line):
                releases.append((position, match[1], post.author))
            elif match := ADMIT_LINE.fullmatch(line):
                admits.append((position, int(match[1])))
    in_force = [
        (expires, owner, reason, url) for position, owner, expires, reason, url in freezes
        if expires > now and not any(
            later > position and (_from_maintainer(by, author)
                                  or queue_pr._releases(owner, by, author))
            for later, by, author in releases)]
    if not in_force:
        return None
    expires, owner, reason, url = max(in_force)
    last_release = max((position for position, _, _ in releases), default=(-1, -1))
    admitted = frozenset(pr for position, pr in admits if position > last_release)
    return owner, expires, reason, url, admitted


def active_freezes(owner: str, name: str, now: datetime.datetime) -> list[Freeze]:
    """Every freeze in force on the repository. One list request when nothing is labelled."""
    found = []
    for holder, is_pr in fetch_holders(owner, name):
        state = freeze_in_force(fetch_comments(owner, name, holder), now)
        if state is not None:
            found.append(Freeze(holder, is_pr, *state))
    return found


def holds(freezes: list[Freeze], number: int) -> bool:
    """Whether pull request `number` is the holder of a freeze in force."""
    return any(freeze.holder == number and freeze.holder_is_pr for freeze in freezes)


def refusal(freezes: list[Freeze], number: int) -> str | None:
    """Why pull request `number` may not be queued under `freezes`, or `None`."""
    for freeze in freezes:
        if (freeze.holder == number and freeze.holder_is_pr) or number in freeze.admitted:
            continue
        until = freeze.expires.strftime("%Y-%m-%dT%H:%MZ")
        return (f"the merge queue is frozen by #{freeze.holder} until {until} "
                f"(owner={freeze.owner}, {freeze.url}): {freeze.reason}; queue it when the freeze "
                f"ends, or ask its owner for `FREEZE-ADMIT #{number} by=<id> reason=...` on "
                f"#{freeze.holder} if the landing needs this change first")
    return None


def _gh(*args: str) -> None:
    result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())


def _comment(owner: str, name: str, number: int, body: str) -> None:
    _gh("-X", "POST", f"repos/{owner}/{name}/issues/{number}/comments", "-f", f"body={body}")


def _ensure_label(owner: str, name: str) -> None:
    result = subprocess.run(
        ["gh", "api", "-X", "POST", f"repos/{owner}/{name}/labels", "-f", f"name={LABEL}",
         "-f", "color=b60205", "-f", f"description={LABEL_DESCRIPTION}"],
        capture_output=True, text=True)
    if result.returncode != 0 and "already_exists" not in result.stdout + result.stderr:
        raise GhError(result.stderr.strip() or result.stdout.strip())


def start(owner: str, name: str, number: int, freeze_owner: str, until: str, reason: str,
          now: datetime.datetime) -> str:
    """Label `number` and post its FREEZE line; returns the line."""
    expires = queue_pr._record_time(until)
    if expires <= now:
        raise GhError(f"until={until} has already passed")
    if expires > now + FREEZE_LEASE:
        hours = int(FREEZE_LEASE.total_seconds() // 3600)
        raise GhError(f"a FREEZE line binds for at most {hours} hours; choose an earlier "
                      "`--until` and renew the freeze with a fresh line if the landing needs it")
    line = f"FREEZE owner={freeze_owner} until={until} reason={reason}"
    _ensure_label(owner, name)
    _gh("-X", "POST", f"repos/{owner}/{name}/issues/{number}/labels", "-f", f"labels[]={LABEL}")
    _comment(owner, name, number,
             f"{line}\n\nThe merge queue is frozen for this landing: `scripts/queue_pr.py` "
             "refuses other pull requests until the line above expires, is released with "
             "`FREEZE-RELEASED`, or this is closed or merged. Review and approval continue; "
             "queue approved heads afterwards.")
    return line


def admit(owner: str, name: str, number: int, pr: int, by: str, reason: str) -> str:
    line = f"FREEZE-ADMIT #{pr} by={by} reason={reason}"
    _comment(owner, name, number, line)
    return line


def release(owner: str, name: str, number: int, by: str, reason: str) -> str:
    """Post the FREEZE-RELEASED line on `number` and remove its label; returns the line."""
    line = f"FREEZE-RELEASED by={by} reason={reason}"
    _comment(owner, name, number, line)
    result = subprocess.run(
        ["gh", "api", "-X", "DELETE", f"repos/{owner}/{name}/issues/{number}/labels/{LABEL}"],
        capture_output=True, text=True)
    if result.returncode != 0 and "Label does not exist" not in result.stdout + result.stderr:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    return line


def status(owner: str, name: str, now: datetime.datetime) -> int:
    holders = fetch_holders(owner, name)
    frozen = False
    for holder, is_pr in holders:
        state = freeze_in_force(fetch_comments(owner, name, holder), now)
        if state is None:
            print(f"#{holder} carries `{LABEL}` with no FREEZE line in force: a stale label "
                  "that freezes nothing; remove it.")
            continue
        frozen = True
        freeze_owner, expires, reason, url, admitted = state
        print(f"Frozen by #{holder} until {expires.strftime('%Y-%m-%dT%H:%MZ')} "
              f"(owner={freeze_owner}, {url}): {reason}")
        allowed = ([f"#{holder} itself"] if is_pr else []) + [f"#{n}" for n in sorted(admitted)]
        print("  may be queued: " + (", ".join(allowed) if allowed else "nothing"))
    if not frozen:
        print("The merge queue is not frozen.")
    return 1 if frozen else 0


def _id(value: str) -> str:
    if not ID.fullmatch(value):
        raise argparse.ArgumentTypeError("an ID of letters, digits, '.', '_' or '-'")
    return value


def _reason(value: str) -> str:
    if "\n" in value or not any(ch.isalnum() for ch in value):
        raise argparse.ArgumentTypeError("one line of text")
    return value.strip()


def _until(value: str) -> str:
    if not re.fullmatch(queue_pr.RECORD_TIME, value):
        raise argparse.ArgumentTypeError("a UTC time written YYYY-MM-DDTHH:MMZ")
    return value


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--repo", default=queue_pr.REPO,
                        help=f"OWNER/NAME (default {queue_pr.REPO})")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("status", help="report freezes in force")
    starting = commands.add_parser("start", help="label NUMBER and post its FREEZE line")
    starting.add_argument("number", type=int, help="the pull request or issue that holds it")
    starting.add_argument("--owner", type=_id, required=True, dest="freeze_owner")
    starting.add_argument("--until", type=_until, required=True)
    starting.add_argument("--reason", type=_reason, required=True)
    admitting = commands.add_parser("admit", help="let PR be queued during the freeze on NUMBER")
    admitting.add_argument("number", type=int)
    admitting.add_argument("pr", type=int)
    admitting.add_argument("--by", type=_id, required=True)
    admitting.add_argument("--reason", type=_reason, required=True)
    releasing = commands.add_parser("release", help="end the freeze on NUMBER")
    releasing.add_argument("number", type=int)
    releasing.add_argument("--by", type=_id, required=True)
    releasing.add_argument("--reason", type=_reason, required=True)
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    owner, name = args.repo.split("/", 1)
    try:
        if args.command == "status":
            return status(owner, name, queue_pr.utc_now())
        if args.command == "start":
            line = start(owner, name, args.number, args.freeze_owner, args.until, args.reason,
                         queue_pr.utc_now())
        elif args.command == "admit":
            line = admit(owner, name, args.number, args.pr, args.by, args.reason)
        else:
            line = release(owner, name, args.number, args.by, args.reason)
    except GhError as error:
        print(f"queue_freeze: {error}", file=sys.stderr)
        return 2
    print(f"Posted on #{args.number}: {line}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
