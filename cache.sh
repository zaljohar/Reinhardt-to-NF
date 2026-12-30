#!/usr/bin/env bash
set -euo pipefail
mapfile -t modules < <(awk '/^import Mathlib/{print $2}' DirectRoute.lean Ground.lean Tableau.lean | sort -u)
lake exe cache get "${modules[@]}"
