#!/usr/bin/env bash
# Offline Python 3.11 or later, standard library only.
set -euo pipefail
unset PYTHONOPTIMIZE
D="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
JOB="${1:-$D/reproduced}"
if [ -e "$JOB" ]; then echo "Use a fresh output directory: $JOB" >&2; exit 2; fi
mkdir -p "$JOB"/{results,logs}
export KROOT="$(cd "$JOB" && pwd)"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
for name in book9 check9 markcheck9 bins9; do
  python3 -IB -c 'import runpy,sys;sys.path.insert(0,sys.argv[1]);runpy.run_module(sys.argv[2],run_name="__main__")' "$D/src" "$name" | tee "$KROOT/logs/$name.log"
done
for p in "$D"/expected/G217_*.json; do
  cmp "$p" "$KROOT/results/$(basename "$p")"
done
echo 'PASS G217 finite candidate replay, seven byte-identical JSON, no verification of analytic sources'

