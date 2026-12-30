#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_ABORT_ON_PANIC=1
out="$PWD/report"
mkdir -p "$out"
run() {
  local name=$1
  shift
  echo "Running $name"
  printf 'Command %q ' "$1" >"$out/$name.log"
  printf '%q ' "${@:2}" >>"$out/$name.log"
  echo >>"$out/$name.log"
  if "$@" >>"$out/$name.log" 2>&1; then
    echo "PASS $name (exit 0)" >>"$out/$name.log"
    echo "PASS $name" >>"$out/status.txt"
  else
    echo "FAIL $name" >>"$out/status.txt"
    tail -25 "$out/$name.log"
    return 1
  fi
}
: >"$out/status.txt"
run versions lean --version
run integrity sha256sum -c verification/freeze.sha256
run build lake build Audits Measurable
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
for module in DirectRoute Measurable Tableau Ground Clauses TermModel Realization Completeness Consistency PlainZFR ScopedNF Stress Audits; do
  run "kernel-$module" lean --trust=0 "$module.lean"
done
run leanchecker leanchecker DirectRoute Measurable Tableau Ground Clauses TermModel Realization Completeness Consistency PlainZFR ScopedNF Stress Audits
export INVENTORY_EXPORT="$out/safe.txt"
run inventory lean --trust=0 verification/Inventory.lean
cp verification/{roots.txt,*.json,Challenge.lean,Solution.lean,Control.lean,prim.txt} "$out/"
cp AUDIT.md "$out/"
cd "$out"
export LEAN_PATH="$PWD:$LEAN_PATH"
for set in endpoints safe; do
  list=roots
  if [[ $set == safe ]]; then list=safe; fi
  mapfile -t roots < "$list.txt"
  leanexport Audits -- "${roots[@]}" > "$set.ndjson" 2>"$set-export.log"
  sha256sum "$set.ndjson" >>"$set-export.log"
done
run coverage python3 ../verification/check_exports.py
read -ra prim <prim.txt
for mod in Challenge Solution Control; do
  run "compile-$mod" lean --trust=0 -o "$mod.olean" "$mod.lean"
  leanexport "$mod" -- Frozen.transfer Frozen.sequence Frozen.levels Frozen.consistency Frozen.expanded Frozen.finiteTransfer Frozen.plain Frozen.scoped "${prim[@]}" >"$mod.ndjson" 2>"$mod-export.log"
  sha256sum "$mod.ndjson" >>"$mod-export.log"
done
sha256sum Challenge.ndjson Control.ndjson Solution.ndjson endpoints.ndjson safe.ndjson > exports.sha256
cmp exports.sha256 ../verification/exports.sha256
bash ../verification/replay.sh
