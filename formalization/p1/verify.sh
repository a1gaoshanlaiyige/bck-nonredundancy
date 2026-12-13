#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
root_parts=(C6 Slices Affine Finite Unbounded)
parts=(Parabolas Witnesses Counts Primes Interval AllLarge CompleteUpper CompleteExamples MatrixTrace LocalPairs LevelGrowth GeneralUpper SwitchTransfer SwitchUpper DynamicTrace OrderedCore OrderedUpper OrderedSwitch SingleStep DirectCharge MixedUpper MixedSwitch PunctureTwo AllNine BCKBridge Erasure ForestLedger CrossLines CenteredSquares SharpErasure BlockCuts CrossCorrection OrderedJoins Preclear LinearErasure AnchorPairs ExactJoins ExactUpper LatinLower ExactChain PrivateStar StarMoves StarTop StarBudget StarColumn StarFrame StarTickets StarAssembly StarDense StarLines StarForms StarGiant StarSparse StarReserve StarWedges StarEdges StarNeighborhood StarUnion StarForks StarDegrees StarRigidity PrivateExact StarRim StarIncident PrivateStrong StarActive StarPayments StarRectangle StarRimPairs StarSplitMoment PrivateThreshold PrivatePath PrivatePin PrivateFan PrivateSmall PrivateSquare PrivateBoost PrivateThorn PrivateBoard PrivateSaturate PrivateEight StarTouch StarCredit StarRotate StarIncrement StarBurst StarHot StarThermal StarDual PrivateThermal)
for item in "${parts[@]}"; do cp -- "$item.lean" "$tmp/"; done
for item in "${root_parts[@]}"; do cp -- "../../$item.lean" "$tmp/"; done
cp -- ../../lean-toolchain "$tmp/"
cd -- "$tmp"
export LEAN_PATH="$PWD"
"${LEAN_BIN:-lean}" --version
for item in "${root_parts[@]}" "${parts[@]}"; do "${LEAN_BIN:-lean}" -o "$item.olean" "$item.lean"; done
