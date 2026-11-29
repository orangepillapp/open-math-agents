#!/usr/bin/env bash
# Exercise the production budget and admission paths without GitHub or a writer.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); export ROOT
trap 'touch "$ROOT/finish"; wait; rm -rf "$ROOT"' EXIT
mkdir -p "$ROOT/base/.github" "$ROOT/done" "$ROOT/review-rows"
cd "$ROOT"
touch queue.tsv verdicts.log
source "$repo/tools/merger_workers.sh"
source "$repo/tools/merger_order.sh"
source "$repo/tools/merger_pick.sh"
sed -n '/^budget() {/,/^}/p' "$repo/tools/merger_loop.sh" > budget.sh
source budget.sh
sed -n '/^  # every free slot takes/,/^  sleep 1/{ /^  sleep 1/!p; }' "$repo/tools/merger_loop.sh" > admit.sh
grep -q 'can_admit_review_slot' admit.sh
control="$ROOT/base/.github/merger-workers"
SLOTS=2; MAXS=12; SZ=100; NOW=$(date +%s); expiry=$(( NOW + 300 ))
review_worker_target "$NOW"
[[ "$TARGET_SLOTS" = 2 ]]
for config in 'use 49' 'use 00' 'use 12 extra' 'other 12'; do
  echo "$config $expiry" > "$control"; review_worker_target "$NOW"; [[ "$TARGET_SLOTS" = 2 ]]
done
echo "use 40 $expiry" > "$control"
review_worker_target "$NOW"; [[ "$TARGET_SLOTS" = 12 ]]
review_worker_target "$expiry"; [[ "$TARGET_SLOTS" = 2 ]]

# A comparable sample can grant extra capacity. Unknown, low and excessively
# different readings cannot grant it, even when the control file is valid.
OMA_TOKEN_FILE=none
gh() {
  [[ "${MOCK_DOWN:-0}" = 0 ]] || return 1
  if [[ "${!#}" = .resources.core.limit ]]; then echo 15000; else echo "$rem_value $reset_value 9000 $reset_value"; fi
}
nap() { :; }
rem_value=13995; reset_value=$(( NOW + 3600 ))
sample() {
  PREV_T=$(( $(date +%s) - 15 )); PREV_RESET=$reset_value; PREV_REM=$1; unset BURN_AVG
  budget
}
echo 2 > busy
sample 14000; [[ $(cat slots_cap) = 12 ]]
MOCK_DOWN=1; sample 14000; [[ $(cat slots_cap) = 2 ]]; MOCK_DOWN=0
sample 14994; [[ $(cat slots_cap) = 2 ]]
rem_value=650; sample 850; [[ $(cat slots_cap) = 2 ]]
rem_value=13995; sample 14000; [[ $(cat slots_cap) = 12 ]]
review_worker_target "$NOW"; RUNNING_REVIEWS=2
echo "$(( NOW - 1 ))" > extra_slots_until
if can_admit_review_slot 3; then exit 1; fi
echo "$expiry" > extra_slots_until
if can_admit_review_slot 3; then exit 1; fi
OMA_ORDER_MODE=use; ORDER_END=$(( NOW - 1 ))
if can_admit_review_slot 3; then exit 1; fi
ORDER_END=$expiry; can_admit_review_slot 3
NEW_CHECKOUT=0
df() { printf 'heading\nvolume 1 2 %s 4 /\n' "$FREE"; }
FREE=3100
if can_prepare_review_slot 3; then exit 1; fi
FREE=5000; can_prepare_review_slot 3
if can_prepare_review_slot 4; then exit 1; fi
unset -f df

# Run the actual dispatch loop with ordinary workers held open on a local signal.
declare -A SPID=() SLOT_TICKET=() SLOT_HEADS=() SLOT_ROW=() SLOT_FAST=()
ORDER_DIR="$ROOT/order"; mkdir -p "$ORDER_DIR"
echo "use $expiry" > "$ROOT/base/.github/merger-review-order"
ORDER_SEQ=0; ORDER_ROWS="$ROOT/review-rows"; ORDER_BROKEN=0; LAST_ORDER_RETRY=$NOW
QI=0; LAST_QSAVE=$NOW; START=0; QL=()
for (( n=1; n<=25; n++ )); do
  printf -v row '%s\t%040d\t1\turl\t2026-01-01T00:00:00Z\tsuccess\tcheck-proof #%s\t' "$n" "$n" "$n"
  QL+=("$row")
done
declare -A SYNCED=() SYNCED_AT=() SYNC_RETRY=()
TOOLS_REV=version-one; SYNC_PID=""; SYNC_SLOT=""; MAXS=4
sync_slot() {
  [[ ${SYNC_FAIL:-0} = 0 ]] || return 1
  while [[ -e "$ROOT/pause-copy" && ! -e "$ROOT/finish" ]]; do sleep .05; done
  mkdir -p "$ROOT/base_$1"
}
verdict() { while [[ ! -e "$ROOT/finish" ]]; do sleep .05; done; }
step() { NOW=$(date +%s); source ./admit.sh || return $?; }
touch budget_low; step; [[ "$QI" = 0 ]]; rm budget_low
SYNC_FAIL=1; step; finish_slot_sync wait
[[ "$QI" = 0 && ! -e done/1.1 && ${SYNC_RETRY[1]} -gt "$NOW" ]]; SYNC_FAIL=0
# Slot one is retrying. Slot two can prepare, then repeatedly serve eligible
# rows while another checkout is blocked. A pending copy owns no queue row.
step; finish_slot_sync wait
touch pause-copy; step
[[ "$QI" = 1 && "$SYNC_SLOT" = 3 && ! -e done/2.1 ]]
kill "${SPID[2]}"; wait "${SPID[2]}" || true
step; [[ "$QI" = 2 && "$SYNC_SLOT" = 3 && ! -e done/3.1 ]]
# A trusted tools update during the delayed copy invalidates its result.
TOOLS_REV=version-two; rm pause-copy; finish_slot_sync wait
[[ ${SYNCED[3]} = version-one ]]
SYNC_RETRY[1]=0
for (( k=0; k<6; k++ )); do step; finish_slot_sync wait; done
[[ "$QI" = 5 && "$BUSY" = 4 && ${SYNCED[3]} = version-two ]]
# No admissions while high slots drain after an expiry, even if low slots are vacant.
echo "use 40 $(( NOW - 1 ))" > "$control"
kill "${SPID[1]}" "${SPID[2]}"
wait "${SPID[1]}" || true; wait "${SPID[2]}" || true
step; [[ "$QI" = 5 && "$BUSY" = 2 ]]
touch finish; wait
step; finish_slot_sync wait; step; [[ "$QI" -ge 6 ]]
echo 'Timed worker capacity, disk limit, budget pause, expiry, and checkout retry passed.'
