#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
parts=(Parabolas Witnesses Counts Primes Interval AllLarge CompleteUpper CompleteExamples MatrixTrace LocalPairs LevelGrowth GeneralUpper SwitchTransfer SwitchUpper DynamicTrace OrderedCore OrderedUpper OrderedSwitch SingleStep DirectCharge MixedUpper MixedSwitch PunctureTwo)
for item in "${parts[@]}"; do cp -- "$item.lean" "$tmp/"; done
cp -- ../../lean-toolchain "$tmp/"
cd -- "$tmp"
export LEAN_PATH="$PWD"
"${LEAN_BIN:-lean}" --version
for item in "${parts[@]}"; do "${LEAN_BIN:-lean}" -o "$item.olean" "$item.lean"; done
