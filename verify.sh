#!/usr/bin/env bash
# Builds the project, checks the axioms used, and replays every module in Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")"
modules=(DirectRoute Tableau Ground Clauses TermModel Realization Completeness Consistency PlainZFR ScopedNF Stress)
lake build
echo "== no sorry, added axiom or native_decide in the sources"
if grep -nwE 'sorry|admit|axiom|native_decide|unsafe' "${modules[@]/%/.lean}"; then exit 1; fi
echo "== axioms of the main theorems"
got=$(printf '%s\n' 'import Stress' '#print axioms ZR.nf_direct' '#print axioms Transfer.conNF_of_conZFR' \
  '#print axioms Transfer.finite_contradiction_transfer' '#print axioms Stress.crossed' | lake env lean --stdin)
echo "$got"
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' <<<"$got")" = 4
echo "== kernel replay"
lake env leanchecker "${modules[@]}"
echo "PASS"
