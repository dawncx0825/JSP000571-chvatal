#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
python3 scripts/check-source.py
lake build Challenge Solution Audit
lake env lean Audit.lean
lake env leanchecker --verbose Chvatal Challenge Solution Audit
lake env leanchecker --fresh Solution
printf '%s\n' 'Solution replay passed'
