#!/usr/bin/env bash
# Run from a checkout. This script never allocates an accelerator.
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
lake env leanchecker -v Model Check Observe Encode Selection Schedule GridCover Contract ExpInterval StreamCheck Events ReusableCDF Limits Specialize Floor AdaptiveCDF EndToEnd ErrorBudget CertifiedAdaptive ScheduleBounds
for f in examples/*/Witness.lean; do
    lake env lean "$f"
done
"${PYTHON:-python3}" -m unittest discover -s tests -v
"${PYTHON:-python3}" -m tools.error_budget --check
"${PYTHON:-python3}" -m tools.audit_proofs --check
"${PYTHON:-python3}" examples/end_to_end/demo.py
if [ "${1:-}" = "--theory" ]; then
    cd theory
    args=()
    if [ -n "${LEAN_PACKAGES_JSON:-}" ]; then args+=("--packages=$LEAN_PACKAGES_JSON" "--no-cache"); fi
    lake "${args[@]}" --wfail build
    # Each checker imports Mathlib. Run them sequentially to limit peak memory.
    for module in Sampling.CDF Sampling.Filters Sampling.Laws Sampling.GumbelRace Sampling.ExpBounds Sampling.Events; do
        lake "${args[@]}" env leanchecker -v "$module"
    done
fi
