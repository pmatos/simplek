#!/usr/bin/env bash
# Build simplek into build/simplek with the pinned Mojo toolchain.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
mkdir -p build
uv run mojo build -I . simplek.mojo -o build/simplek
