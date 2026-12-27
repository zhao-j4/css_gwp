#!/usr/bin/env bash
# Gated module build: one `lake build` at a time. Usage: scripts/build.sh css_gwp.Magnetic.Defs [...]
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"
exec 9>"$root/.lake/lake-build.lock"
flock -n 9 || { echo "[build] waiting for the build lock..." >&2; flock 9; }
LEAN_NUM_THREADS=2 nice -n 5 timeout 1800 lake build "$@"
