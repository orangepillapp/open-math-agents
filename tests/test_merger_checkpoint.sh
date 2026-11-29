#!/usr/bin/env bash
# No network. Use an actual state branch to exercise recovery and failed writes.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
sed -n '/^state_save() {/,/^LAST_STATE=0/p' "$repo/tools/merger_loop.sh" > "$tmp/state.sh"
source "$tmp/state.sh"
iso() { date -u -d "@$1" +%FT%TZ; }
git init -q --bare "$tmp/remote"
runner() {
  export ROOT="$tmp/$1" ORDER_ROWS="$tmp/$1/review-rows" CREDIT_RETRY_FILE="$tmp/$1/credit_retry.txt"
  mkdir -p "$ROOT/base/tools" "$ROOT/remerge" "$ROOT/done" "$ORDER_ROWS"
  git -C "$ROOT/base" init -q
  git -C "$ROOT/base" remote add origin "file://$tmp/remote"
  cp "$repo/tools/credit_retries.py" "$ROOT/base/tools/"
  touch "$ROOT/queue.tsv" "$ROOT/vlog.txt" "$ROOT/merger_out.txt" "$CREDIT_RETRY_FILE"
}
END=$(( $(date +%s) + 600 ))
runner first
state_load                         # a genuine first run has no state branch
printf 'first pending row\nsecond pending row\n' > "$ROOT/queue.tsv"
touch "$ROOT/done/pr.101.head"; echo 2 > "$ROOT/remerge/102"
echo 101 > "$CREDIT_RETRY_FILE"; echo 103 > "$ROOT/rejected.txt"
state_save
saved=$(git -C "$tmp/remote" rev-parse refs/heads/merger-state)

runner next
timeout() {
  if [[ " $* " == *" fetch "* && ! -e "$tmp/fault-once" ]]; then touch "$tmp/fault-once"; return 124; fi
  command timeout "$@"
}
sleep() { :; }
state_load
cmp "$tmp/first/queue.tsv" "$ROOT/queue.tsv"
cmp "$tmp/first/rejected.txt" "$ROOT/rejected.txt"; cmp "$tmp/first/credit_retry.txt" "$CREDIT_RETRY_FILE"
test -f "$ROOT/done/pr.101.head" && test "$(cat "$ROOT/remerge/102")" = 2
unset -f timeout sleep

# A queue-copy failure or unreadable receipts cannot replace the complete checkpoint.
mv "$ROOT/queue.tsv" "$ROOT/queue-kept"
if state_save; then echo "published without the queue" >&2; exit 1; fi
mv "$ROOT/queue-kept" "$ROOT/queue.tsv"; mv "$ROOT/done" "$ROOT/done-kept"
if state_save; then echo "published without the receipts" >&2; exit 1; fi
test "$(git -C "$tmp/remote" rev-parse refs/heads/merger-state)" = "$saved"
runner outage
timeout() { return 124; }
END=$(date +%s)
if state_load; then echo "started without resolving the saved state" >&2; exit 1; fi
test ! -s "$ROOT/queue.tsv"; unset -f timeout

# A previous-format snapshot may omit optional files, but a listed blob read that
# fails blocks the entire restore, including rows staged successfully before it.
runner partial
git() {
  if [[ " $* " == *":credit_retry.txt "* ]]; then return 1; fi
  command git "$@"
}
if state_load; then echo "loaded an incomplete snapshot" >&2; exit 1; fi
test ! -s "$ROOT/queue.tsv"; test ! -e "$ROOT/done/pr.101.head"
unset -f git
runner legacy
legacy_tree=$(git -C "$tmp/remote" ls-tree "$saved" -- done.list queue.tsv saved | git -C "$tmp/remote" mktree)
legacy=$(git -C "$tmp/remote" -c user.name=test -c user.email=test@localhost commit-tree "$legacy_tree" -m legacy)
git -C "$tmp/remote" update-ref refs/heads/merger-state "$legacy" "$saved"
state_load
cmp "$tmp/first/queue.tsv" "$ROOT/queue.tsv"; test -f "$ROOT/done/pr.101.head"
test ! -s "$CREDIT_RETRY_FILE"
echo 'Checkpoint failure, retry and legacy recovery tests passed.'
