#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for tool in front tri; do
  prefix=tri
  if [[ $tool == front ]]; then prefix=""; fi
  g++ -std=c++17 -O3 -Wall -Wextra src/"$tool".cpp -o "$tmp/$tool"
  for sign in -1 1; do
    out=max
    if [[ $sign == -1 ]]; then out=min; fi
    f="$prefix$out.txt"
    "$tmp/$tool" "$sign" "$tmp/$f"
    cmp "$tmp/$f" "data/$f"
    cmp "$tmp/$f.cmp" "data/$f.cmp"
  done
done
python3 src/certify.py "$tmp/results"
diff -r results "$tmp/results"
python3 src/lemmas.py
python3 src/witness.py
python3 src/unrestricted.py
python3 src/replay.py
python3 src/right_atlas.py
python3 src/small_max.py
python3 src/attainment.py
