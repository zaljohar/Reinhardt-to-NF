#!/usr/bin/env bash
set -euo pipefail
base=$(realpath "$(dirname "$0")")
cd "${1:-$base/../report}"
out=$PWD
unset LEAN_PATH
if [[ ! -d /run/user ]]; then
  export COMPARATOR_BWRAP="$base/bwrap-private-run"
fi
sha256sum -c exports.sha256
run() {
  local name=$1
  shift
  echo "Running $name"
  printf 'Command %q ' "$1" >"$out/$name.log"
  printf '%q ' "${@:2}" >>"$out/$name.log"
  echo >>"$out/$name.log"
  if "$@" >>"$out/$name.log" 2>&1; then
    echo "PASS $name (exit 0)" >>"$out/$name.log"
    echo "PASS $name" >>"$out/replay-status.txt"
  else
    echo "FAIL $name" >>"$out/replay-status.txt"
    tail -25 "$out/$name.log"
    return 1
  fi
}
: >replay-status.txt
failed=0
for set in endpoints safe Challenge; do
  run "$set-paranoid" lake check --paranoid --from-export="$set.ndjson" || failed=1
done
for set in endpoints safe; do
  run "$set-strict" nanoda_bin "$set.json" || failed=1
done
cmp=(lake comparator --challenge-from-export=Challenge.ndjson)
run comparison "${cmp[@]}" --paranoid --solution-from-export=Solution.ndjson || failed=1
reject() {
  local name=$1 pattern=$2
  shift 2
  if "$@" >"$name.log" 2>&1 || ! grep -Ei "$pattern" "$name.log"; then
    echo "FAIL $name" >> replay-status.txt
    failed=1
  else
    echo "PASS $name (expected rejection)" >> replay-status.txt
  fi
}
reject changed-statement "statement.*match.*Frozen.consistency" "${cmp[@]}" --solution-from-export=Control.ndjson
reject forbidden "axiom.*(permit|allow)|(permit|allow).*axiom" nanoda_bin forbidden.json
if [[ $failed == 0 ]]; then
  grep -E "^Audit [1-7] " coverage.log > audits.txt
  test "$(wc -l < audits.txt)" -eq 7
  sed -E "s|^Audit ([1-7]) ([a-z]+):.*|PASS audit \1 \2|" audits.txt >> replay-status.txt
fi
cat replay-status.txt
exit "$failed"
