#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
bck=(C6 Slices Affine Finite Unbounded)
p1=(Parabolas Witnesses Counts Primes Interval)
for item in "${bck[@]}"; do cp -- "$item.lean" "$tmp/"; done
for item in "${p1[@]}"; do cp -- "formalization/p1/$item.lean" "$tmp/"; done
cp -- LogBound.lean "$tmp/"
parts=("${bck[@]}" "${p1[@]}" LogBound)
cp -- lean-toolchain "$tmp/"
cd -- "$tmp"
export LEAN_PATH="$PWD"
"${LEAN_BIN:-lean}" --version
for item in "${parts[@]}"; do "${LEAN_BIN:-lean}" -o "$item.olean" "$item.lean"; done
