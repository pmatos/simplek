#!/usr/bin/env bash
# Build simplek and run it on the arena tests. Fails on any mismatch
# against Lean's recorded verdicts. Downloads the tests on first use.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
[ -d tests/arena ] || scripts/fetch_tests.sh
scripts/build.sh
uv run --no-sync python scripts/run_arena.py --timeout "${SIMPLEK_TIMEOUT:-60}"
