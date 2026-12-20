#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1
export GIT_OPTIONAL_LOCKS=0

echo "== running primary Python consistency & graph6 checks (check.py)"
python3 -O check.py

echo "== running independent complement-graph checker (crosscheck.py)"
python3 -O crosscheck.py

if [ ! -d ".lake/packages/mathlib/.lake/build" ]; then
  echo "== fetching Mathlib build cache"
  lake exe cache get || echo "(cache fetch unavailable; building from source)"
fi

echo "== running Lean 4 build, leanchecker kernel replay (57 Core modules and Solution), and 28-theorem axiom audit (gate.sh)"
bash gate.sh

echo "== running negative proof-sensitivity mutation controls (negative.py)"
python3 negative.py

echo "== ALL CHECKS PASSED"
