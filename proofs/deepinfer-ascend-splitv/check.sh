#!/usr/bin/env bash
# Build and replay all 18 Ascend-native Split-V DeepInfer Lean 4.37 modules (plus Layer-2 Sampling).
set -euo pipefail
cd "$(dirname "$0")"

ASCEND_MODS=(
  AscendText.Kit
  AscendText.K00NormChunk
  AscendText.K01NormReduce
  AscendText.K02TopkWeights
  AscendText.K03CutoffTopk
  AscendText.K04SortedParts
  AscendText.K05CutoffFull
  AscendText.K05CutoffFullTTIR
  AscendText.K06RetainedChunk
  AscendText.K07sWriteTotalsSample
  AscendText.K07vWriteTotalsVerify
  AscendText.K08sSumGroupsSample
  AscendText.K08vSumGroupsVerify
  AscendText.K09sDrawSample
  AscendText.K09vDrawVerify
  AscendPTX
  AscendTTIR
  AscendEndToEnd
)

if [ -n "${LACHESIS_BUILD:-}" ] && [ -n "${THEORY_BUILD:-}" ]; then
  BUILD_DIR="${BUILD_DIR:-$PWD/build}"
  mkdir -p "$BUILD_DIR/AscendText"
  LP="$BUILD_DIR:$THEORY_BUILD:$LACHESIS_BUILD"
  if [ -n "${MATHLIB_LAKE_DIR:-}" ]; then
    LP="$LP:$MATHLIB_LAKE_DIR/build/lib/lean"
    for p in "$MATHLIB_LAKE_DIR"/packages/*/.lake/build/lib/lean; do
      [ -d "$p" ] && LP="$LP:$p"
    done
  fi
  export LEAN_PATH="$LP${LEAN_PATH:+:$LEAN_PATH}"
  for mod in "${ASCEND_MODS[@]}"; do
    rel="${mod//.//}"
    out="$BUILD_DIR/${rel}.olean"
    mkdir -p "$(dirname "$out")"
    rm -f "${out}"*
    lean -DwarningAsError=true -s 131072 -R "$PWD" -o "$out" "$PWD/${rel}.lean"
  done
  SMODS=$(find "$THEORY_BUILD" -name "*.olean" | sed "s|^$THEORY_BUILD/||; s|\.olean$||; s|/|.|g" | sort)
  leanchecker -v $SMODS "${ASCEND_MODS[@]}"
else
  args=()
  if [ -n "${LEAN_PACKAGES_JSON:-}" ]; then
    args+=("--packages=$LEAN_PACKAGES_JSON" "--no-cache")
  fi
  lake "${args[@]}" --wfail build
  lake "${args[@]}" env leanchecker -v "${ASCEND_MODS[@]}"
fi
