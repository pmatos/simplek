#!/usr/bin/env bash
# The article quotes the output of intro/simplek.mojo. Check that it holds.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
diff <(uv run mojo run intro/simplek.mojo 2>/dev/null) tests/intro.expected
