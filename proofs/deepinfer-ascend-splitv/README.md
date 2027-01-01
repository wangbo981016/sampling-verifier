# Ascend-Native Split-V DeepInfer — Lean 4.37 Dual-Track Verification

Machine-checked Lean 4.37 + Mathlib + Lachesis formal verification of the
10-kernel / 13-variant Ascend-native Split-V DeepInfer Triton sampling and
speculative verification pipeline (`V = 163840`, `CHUNK_V = 16384`, `S = 10`,
`G = 2048`, `SLOTS = 128`, `NORM_BLOCK = 8192`, `BLOCK_V = 4096`, `K_FAST = 1024`).

## Verification Architecture

1. **Layer-2 Theory (`../../theory/Sampling/AscendSplitV.lean`)**:
   - Permutation-invariant value-only top-k/top-p cutoff (`antitone_perm_unique`,
     `value_only_cutoff_perm_invariant`, `topk_prefix_exact_eq`);
   - Direct probability quantization (`directProb_eq_score`, `directProb_pow2_exact`,
     `directProb_error_budget`, `probWeight_split_exact`);
   - Exact `hi16`/`lo16` 16-bit split and `S = 10` group-sum recombination
     (`hi16_lo16_recompose`, `sum_groups_hilo_exact`, `sum_groups_hilo_eq_fullGroupTotal`);
   - Exact 3-limb `10+11+11` FP32 summation for up to `4096` `u32` values
     (`limbs3_recompose`, `sum_u32_3limb_fp32_exact`);
   - Composed TV-error, zero-weight exclusion, `Sampling.Marginal.target_marginal`,
     and `rl-bitwise` batch-size invariance (`ascend_splitV_end_to_end_compose`).
2. **Layer-1 Track 1 (`AscendText/K*.lean`, `AscendPTX.lean`)**:
   - Full Lachesis 4.37 white-box decoding of all 13 sanitized B300 Triton `.ptx`
     variants (`enable_fp_fusion=False, num_warps=1`, ZERO `.rn.ptx` patching):
     `unfused = 0`, `guardedUni = 0`, `sm_103a`, `.reqntid (32, 1, 1)`, `peers = false`,
     `paired = false`, ZERO atomics of any kind, ZERO grid/cluster sync, ZERO
     `div.approx`/`rcp.approx`, ZERO `approx` of any kind on `08s/08v/09s/09v`,
     ZERO `nctaid`, `part_q` verify store increases, algorithmic immediates, and
     Lachesis `alu` word-level refinement.
3. **Layer-1 Track 2 (`AscendText/K*.lean`, `AscendTTIR.lean`)**:
   - Pure-kernel linear byte-level verification across all 13 real Ascend H910C
     `.ttir` artifacts (`ttir/*.ttir`) with inductive soundness theorems proving
     universal byte-level absence of `tt.get_num_programs` and `tt.atomic*`,
     64-bit `i64` offsets, algorithmic constants (`16384`, `2147483647`, `65535`,
     `65536`, `1023`, `2047`), verify-path `part_q` store/load activation, and
     exact 13/13 Track-1/Track-2 grid-dimensionality correspondence.
4. **End-to-End Composition (`AscendEndToEnd.lean`)**:
   - Unifies Track 1, Track 2, and Layer-2 (`Sampling.AscendSplitV`, `Sampling.SplitV`,
     `Sampling.EndToEnd`, `Sampling.Marginal`) with concrete non-vacuity witnesses.

## Honest Trusted Computing Base (TCB)

- **Proved in Lean 4.37 & replayed by `leanchecker -v`**:
  All Layer-2 theorems (`Sampling.*`), all 13 B300 Triton `.ptx` Lachesis decodes
  and opcode/ABI/constant/word-level theorems, and all 13 real H910C `.ttir`
  byte-level static structure and universal absence theorems.
- **Outside the proof (remaining TCB)**:
  1. BiShengIR / Ascend NPU backend lowering from H910C `.ttir` to `.npubin`
     (no Lachesis-equivalent machine-code formal model exists for Ascend NPU ISA);
  2. Host-side PyTorch/CANN ops (`torch.topk`, `torch.sort`, `cumsum`) feeding
     into the Triton kernels;
  3. Hardware FP32 `tl.exp` / `div.full` accuracy remaining within `ErrorBudget` bounds;
  4. Philox-4x32-10 PRNG uniformity and Lean 4.37 kernel + `leanchecker`.

## Reproducing

```bash
sha256sum -c MANIFEST.sha256
bash check.sh
```
