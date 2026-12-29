#!/usr/bin/env bash
set -euo pipefail
mapfile -t modules < <(awk '/^import Mathlib/{print $2}' ReinhardtToNF.lean ZFRtoNF.lean Ground.lean | sort -u)
lake exe cache get "${modules[@]}"
