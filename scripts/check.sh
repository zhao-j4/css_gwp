#!/usr/bin/env bash
# Gated Lean check for the css project: at most SLOTS Lean compiles at a time.
# Measured: `import Mathlib` ~4.3 GB; narrow-import file (narrow imports) ~1.5 GB. 7 GB machine.
# Usage: scripts/check.sh FILE.lean   (run from anywhere). Waiting for a slot is normal.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SLOTS=${CSS_CHECK_SLOTS:-3}  # the third slot is used only when 4 GB are free
f="$(realpath "$1")"
cd "$root"
case "$(head -c 20000 "$f")" in *"import Mathlib"$'\n'*) SLOTS=1; lockset=all;; *) lockset=one;; esac
waited=""
while :; do
  for i in $(seq 0 $((SLOTS-1))); do
    if [ "$i" -ge 2 ] && [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 4000000 ]; then continue; fi
    exec {fd}>"$root/.lake/lean-check.slot$i"
    if flock -n "$fd"; then
      if [ "$lockset" = all ]; then  # a full-Mathlib check takes every slot
        for j in 1 2 3; do exec {g}>"$root/.lake/lean-check.slot$j"; flock "$g"; done
      fi
      nice -n 5 timeout 1800 lake env lean "$f"; exit $?
    fi
    exec {fd}>&-
  done
  [ -z "$waited" ] && { echo "[check] waiting for a compile slot..." >&2; waited=1; }
  sleep 1
done
