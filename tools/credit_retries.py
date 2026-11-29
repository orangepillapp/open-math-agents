"""Checkpoint and retry merger credits. Producers only append PR numbers to the inbox."""
import os
from pathlib import Path
import subprocess
import sys


def records(path):
    try:
        stream = path.open("rb")
    except FileNotFoundError:
        return
    with stream:
        for line in stream:
            # An interrupted write or a concurrent append cannot confirm a PR.
            if line.endswith(b"\n"):
                yield line[:-1]


def pending(root):
    inbox = Path(os.environ["CREDIT_RETRY_FILE"])
    waiting = {}
    # A reload from the old dispatcher may have removed its active batch from
    # the inbox. The old worker can finish it too. Site credits are idempotent.
    for path in (inbox, root / "credit_todo.txt"):
        for number in records(path):
            if number.isdigit():
                waiting[number] = None
    for record in records(root / "credit_attempts.log"):
        kind, _, number = record.partition(b" ")
        if number in waiting:
            if kind == b"done":
                del waiting[number]
            elif kind == b"try":
                # If the retry failed or was interrupted, give other PRs a turn.
                del waiting[number]
                waiting[number] = None
    return waiting


def main():
    mode = sys.argv[1]
    root = Path(os.environ["CREDIT_RETRY_FILE"]).parent
    waiting = pending(root)
    if mode == "snapshot":
        for number in waiting:
            print(number.decode("ascii"))
        return
    if mode != "retry":
        raise ValueError("expected snapshot or retry")
    # Only the retry worker writes this journal. The surrounding flock also
    # covers workers still finishing across an in-place dispatcher reload.
    work = root / "credit_retry_work"
    work.mkdir(exist_ok=True)
    with (root / "credit_attempts.log").open("ab", buffering=0) as journal:
        for number in list(waiting)[:30]:
            journal.write(b"try " + number + b"\n")
            result = subprocess.run(
                ["bash", root / "base/tools/credit.sh", number],
                cwd=work, env={**os.environ, "CREDIT_RETRY_FILE": os.devnull},
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            )
            if result.returncode == 0:
                journal.write(b"done " + number + b"\n")


if __name__ == "__main__":
    main()
