/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit
import AscendText.K00NormChunk
import AscendText.K01NormReduce
import AscendText.K02TopkWeights
import AscendText.K03CutoffTopk
import AscendText.K04SortedParts
import AscendText.K05CutoffFull
import AscendText.K06RetainedChunk
import AscendText.K07sWriteTotalsSample
import AscendText.K07vWriteTotalsVerify
import AscendText.K08sSumGroupsSample
import AscendText.K08vSumGroupsVerify
import AscendText.K09sDrawSample
import AscendText.K09vDrawVerify

/-!
# Ascend-Native Split-V DeepInfer — Track-1 B300 Triton PTX Certificate (`AscendPTX`)

Unifies all 13 decoded B300 (`sm_103a`, `.reqntid 32, 1, 1`, `enable_fp_fusion=False,
num_warps=1`) Triton `.ptx` variants covering both 10-stage pipelines (`samplePrograms`
and `verifyPrograms`):

1. **All-13 PTX Hygiene & Zero-Atomics Certificate (`ascend_ptx_all13_hygiene`)**:
   * `unfused = 0`, `guardedUni = 0` directly on unmodified Triton PTX (no `.rn.ptx`
     patching needed);
   * `sm_103a`, `.reqntid (32, 1, 1)`, `peers = false`, `paired = false`;
   * ZERO atomics of ANY kind (`isAnyAtom = []`), ZERO grid/cluster sync, ZERO
     `div.approx`/`rcp.approx`, closed CFG (`branchTargetInBounds`), and 64-bit ALU
     offset instructions present on all 13 variants;
   * ZERO `approx` instructions of ANY kind (`isAnyApprox = []`) on all 4 group-sum
     and draw/verify kernels (`08s`, `08v`, `09s`, `09v`);
   * ZERO `nctaid` dependence across all 13 kernels (7 two-dimensional chunk/group
     kernels read `[.ctaid .x, .ctaid .y, .tid .x]`; 6 one-dimensional reduce/cutoff/
     draw kernels read `[.ctaid .x, .tid .x]`).
2. **Verify-Path `part_q` Store Activation & Algorithmic Immediates
   (`ascend_ptx_verify_partq_and_immediates`)**:
   * Global store counts strictly increase on all 3 verify-specialized variants
     (`07v > 07s`, `08v > 08s`, `09v > 09s`);
   * Exact integer immediates `2147483647` (weight cap), `65535` (hi/lo split mask),
     and `1023`/`2047` (3-limb `10+11+11` masks) present in decoded Lachesis ALU ops.
3. **Lachesis `alu` Word-Level Refinement**:
   * 64-bit `global_row` byte offsets including wide `4096 * 655360 = 2,684,354,560 > 2^31`;
   * Unsigned 32-bit `min` cap at `2147483647 < 2^31`;
   * Exact `hi16`/`lo16` (`shr 16`, `and 65535`, `mulLo 65536 + lo`) word decomposition;
   * Exact 3-limb `10+11+11` (`and 1023`, `shr 10 & 2047`, `shr 21`) word decomposition;
   * Philox stream disjointness (`3 * pos₁ ≠ 3 * pos₂ + 2`).
-/

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000

/-- All 13 compiled Ascend-native Split-V B300 Triton PTX kernels. -/
noncomputable def all13Programs : List KDecoded :=
  [ normChunk.program, normReduce.program, topkWeights.program, cutoffTopk.program,
    sortedParts.program, cutoffFull.program, retainedChunk.program,
    writeTotalsSample.program, writeTotalsVerify.program,
    sumGroupsSample.program, sumGroupsVerify.program,
    drawSample.program, drawVerify.program ]

/-- All 10 launches of the `verify = False` (`sample`) pipeline in stream order. -/
noncomputable def samplePrograms : List KDecoded :=
  [ normChunk.program, normReduce.program, topkWeights.program, cutoffTopk.program,
    sortedParts.program, cutoffFull.program, retainedChunk.program,
    writeTotalsSample.program, sumGroupsSample.program, drawSample.program ]

/-- All 10 launches of the `verify = True` (`verify`) pipeline in stream order. -/
noncomputable def verifyPrograms : List KDecoded :=
  [ normChunk.program, normReduce.program, topkWeights.program, cutoffTopk.program,
    sortedParts.program, cutoffFull.program, retainedChunk.program,
    writeTotalsVerify.program, sumGroupsVerify.program, drawVerify.program ]

/-- The 4 exact integer group-sum and draw/verify kernels (`08s/08v/09s/09v`) that
contain zero `approx` instructions of any kind. -/
noncomputable def drawAndSumPrograms : List KDecoded :=
  [ sumGroupsSample.program, sumGroupsVerify.program,
    drawSample.program, drawVerify.program ]

/-- **Track-1 Unified All-13 B300 Triton PTX Hygiene & Zero-Atomics Certificate**. -/
theorem ascend_ptx_all13_hygiene :
    all13Programs.length = 13 ∧
    samplePrograms.length = 10 ∧
    verifyPrograms.length = 10 ∧
    (∀ d ∈ all13Programs,
      Hygienic d ∧ AscendTritonABI d ∧
      matchingPCs isAnyAtom d.body = [] ∧
      matchingPCs isGridOrClusterSync d.body = [] ∧
      matchingPCs isDivOrRcpApprox d.body = [] ∧
      d.body.all (branchTargetInBounds d.body.length) = true ∧
      d.body.any is64BitAlu = true) ∧
    (∀ d ∈ drawAndSumPrograms,
      matchingPCs isAnyAtom d.body = [] ∧
      matchingPCs isGridOrClusterSync d.body = [] ∧
      matchingPCs isAnyApprox d.body = [] ∧
      d.body.all (branchTargetInBounds d.body.length) = true) ∧
    (normChunk.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     normReduce.program.sregs = [.ctaid .x, .tid .x] ∧
     topkWeights.program.sregs = [.ctaid .x, .tid .x] ∧
     cutoffTopk.program.sregs = [.ctaid .x, .tid .x] ∧
     sortedParts.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     cutoffFull.program.sregs = [.ctaid .x, .tid .x] ∧
     retainedChunk.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     writeTotalsSample.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     writeTotalsVerify.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     sumGroupsSample.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     sumGroupsVerify.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] ∧
     drawSample.program.sregs = [.ctaid .x, .tid .x] ∧
     drawVerify.program.sregs = [.ctaid .x, .tid .x]) := by
  have h13 : ∀ d ∈ all13Programs,
      Hygienic d ∧ AscendTritonABI d ∧
      d.body.all (isCleanNoAtomOp d.body.length) = true ∧
      d.body.any is64BitAlu = true := by
    intro d hd
    simp only [all13Programs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨normChunk_certified.hygienic, normChunk_certified.abi, normChunk_clean, normChunk_has_i64⟩
    · exact ⟨normReduce_certified.hygienic, normReduce_certified.abi, normReduce_clean, normReduce_has_i64⟩
    · exact ⟨topkWeights_certified.hygienic, topkWeights_certified.abi, topkWeights_clean, topkWeights_has_i64⟩
    · exact ⟨cutoffTopk_certified.hygienic, cutoffTopk_certified.abi, cutoffTopk_clean, cutoffTopk_has_i64⟩
    · exact ⟨sortedParts_certified.hygienic, sortedParts_certified.abi, sortedParts_clean, sortedParts_has_i64⟩
    · exact ⟨cutoffFull_certified.hygienic, cutoffFull_certified.abi, cutoffFull_clean, cutoffFull_has_i64⟩
    · exact ⟨retainedChunk_certified.hygienic, retainedChunk_certified.abi, retainedChunk_clean, retainedChunk_has_i64⟩
    · exact ⟨writeTotalsSample_certified.hygienic, writeTotalsSample_certified.abi, writeTotalsSample_clean, writeTotalsSample_has_i64⟩
    · exact ⟨writeTotalsVerify_certified.hygienic, writeTotalsVerify_certified.abi, writeTotalsVerify_clean, writeTotalsVerify_has_i64⟩
    · exact ⟨sumGroupsSample_certified.hygienic, sumGroupsSample_certified.abi, sumGroupsSample_clean, sumGroupsSample_has_i64⟩
    · exact ⟨sumGroupsVerify_certified.hygienic, sumGroupsVerify_certified.abi, sumGroupsVerify_clean, sumGroupsVerify_has_i64⟩
    · exact ⟨drawSample_certified.hygienic, drawSample_certified.abi, drawSample_clean, drawSample_has_i64⟩
    · exact ⟨drawVerify_certified.hygienic, drawVerify_certified.abi, drawVerify_clean, drawVerify_has_i64⟩
  have h4 : ∀ d ∈ drawAndSumPrograms,
      d.body.all (isCleanDrawOp d.body.length) = true := by
    intro d hd
    simp only [drawAndSumPrograms, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact sumGroupsSample_draw_clean
    · exact sumGroupsVerify_draw_clean
    · exact drawSample_draw_clean
    · exact drawVerify_draw_clean
  refine ⟨rfl, rfl, rfl, ?_, ?_,
    ⟨normChunk_sregs, normReduce_sregs, topkWeights_sregs, cutoffTopk_sregs,
     sortedParts_sregs, cutoffFull_sregs, retainedChunk_sregs,
     writeTotalsSample_sregs, writeTotalsVerify_sregs,
     sumGroupsSample_sregs, sumGroupsVerify_sregs,
     drawSample_sregs, drawVerify_sregs⟩⟩
  · intro d hd
    obtain ⟨hh, ha, hc, hi⟩ := h13 d hd
    obtain ⟨hat, hgr, hdiv, hbr⟩ := clean_noAtom_unpack d hc
    exact ⟨hh, ha, hat, hgr, hdiv, hbr, hi⟩
  · intro d hd
    exact draw_clean_unpack d (h4 d hd)

/-- **Track-1 Verify-Path `part_q` Store Activation & Key Algorithmic Immediates**:
Directly verified on the Lachesis-decoded B300 PTX instruction streams:
1. Verify kernels emit strictly more `st.global` instructions than their ordinary
   counterparts (`07v > 07s` for `part_q_hi`/`part_q_lo`, `08v > 08s` for
   `part_q`/`part_q_cum`, `09v > 09s` for verify outputs & paired rejection);
2. Key algorithmic constants `2147483647` (weight cap), `65535` (hi/lo 16-bit mask),
   and `1023`/`2047` (3-limb `10+11+11` masks) appear verbatim in decoded ALU ops. -/
theorem ascend_ptx_verify_partq_and_immediates :
    writeTotalsSample.program.body.countP isGlobalStore <
      writeTotalsVerify.program.body.countP isGlobalStore ∧
    sumGroupsSample.program.body.countP isGlobalStore <
      sumGroupsVerify.program.body.countP isGlobalStore ∧
    drawSample.program.body.countP isGlobalStore <
      drawVerify.program.body.countP isGlobalStore ∧
    writeTotalsSample.program.body.any (hasImm 2147483647) = true ∧
    writeTotalsVerify.program.body.any (hasImm 2147483647) = true ∧
    writeTotalsSample.program.body.any (hasImm 65535) = true ∧
    writeTotalsVerify.program.body.any (hasImm 65535) = true ∧
    drawSample.program.body.any (hasImm 2147483647) = true ∧
    drawVerify.program.body.any (hasImm 2147483647) = true ∧
    drawSample.program.body.any (hasImm 1023) = true ∧
    drawSample.program.body.any (hasImm 2047) = true ∧
    drawVerify.program.body.any (hasImm 1023) = true ∧
    drawVerify.program.body.any (hasImm 2047) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [writeTotalsSample.body, writeTotalsVerify.body, List.countP_map, List.countP_map]
    decide +kernel
  · rw [sumGroupsSample.body, sumGroupsVerify.body, List.countP_map, List.countP_map]
    decide +kernel
  · rw [drawSample.body, drawVerify.body, List.countP_map, List.countP_map]
    decide +kernel
  · rw [writeTotalsSample.body, List.any_map]; decide +kernel
  · rw [writeTotalsVerify.body, List.any_map]; decide +kernel
  · rw [writeTotalsSample.body, List.any_map]; decide +kernel
  · rw [writeTotalsVerify.body, List.any_map]; decide +kernel
  · rw [drawSample.body, List.any_map]; decide +kernel
  · rw [drawVerify.body, List.any_map]; decide +kernel
  · rw [drawSample.body, List.any_map]; decide +kernel
  · rw [drawSample.body, List.any_map]; decide +kernel
  · rw [drawVerify.body, List.any_map]; decide +kernel
  · rw [drawVerify.body, List.any_map]; decide +kernel

/-! ## Lachesis `alu` Word-Level Arithmetic Refinements -/

/-- **64-Bit Global Row Offset Exactness (including `> 2^31` byte offsets)**:
For any serving row `rowOffset + localRow < 10^6`, Lachesis 64-bit `cvt`/`add`/`mulLo`
computes the exact byte offset `(rowOffset + localRow) * 655360 < 2^63` with no
32-bit wrap-around; concretely `4096 * 655360 = 2,684,354,560 > 2^31`. -/
theorem ascend_global_row_int64_exact (rowOffset localRow : Nat)
    (hroff : rowOffset < 2 ^ 31) (hlr : localRow < 2 ^ 32)
    (hbound : rowOffset + localRow < 1000000) :
    alu (.add 64) [alu (.cvt 64 32 true) [rowOffset], alu (.cvt 64 32 false) [localRow]] =
      rowOffset + localRow ∧
    alu (.mulLo 64) [rowOffset + localRow, rowBytes] = (rowOffset + localRow) * rowBytes ∧
    (rowOffset + localRow) * rowBytes < 2 ^ 63 := by
  rw [cvt_signed_nonneg hroff, cvt_wide hlr, add_lt (by omega)]
  refine ⟨rfl, mulLo_lt ?_, ?_⟩ <;> (unfold rowBytes; omega)

/-- Concrete wide-batch 64-bit offset witness exceeding `2^31` bytes (`4096 * 655360`). -/
theorem ascend_wide_offset_gt_2pow31 :
    2 ^ 31 < 4096 * rowBytes ∧
    alu (.mulLo 64) [4096, rowBytes] = 4096 * rowBytes := by
  refine ⟨by unfold rowBytes; decide, ?_⟩
  exact mulLo_lt (by unfold rowBytes; decide)

/-- **Unsigned 32-Bit Quantized Weight Cap (`min(w, 2147483647)`)**:
Matches `tl.minimum(w, 2147483647)` in `write_totals_chunk` and `draw_or_verify`. -/
theorem ascend_prob_weight_cap_exact (w : Nat) (hw : w < 2 ^ 32) :
    alu (.min 32 false) [w, 2147483647] = min w 2147483647 ∧
    alu (.min 32 false) [w, 2147483647] < 2 ^ 31 := by
  rw [min32_unsigned hw (by decide)]
  exact ⟨rfl, by omega⟩

/-- **Exact `hi16`/`lo16` 16-Bit Split & 64-Bit Recombination in Lachesis `alu`**:
Refines `write_totals_chunk` (`w >> 16`, `w & 65535`) and `sum_groups`
(`sum_hi * 65536 + sum_lo`) directly onto `Sampling.AscendSplitV.hi16_lo16_recompose`. -/
theorem ascend_hi16_lo16_word_exact (w : Nat) (hw : w < 2 ^ 32)
    (sumHi sumLo : Nat) (hHi : sumHi < 2 ^ 24) (hLo : sumLo < 2 ^ 24) :
    let hi := alu (.shr 32 false) [w, 16]
    let lo := alu (.and 32) [w, 65535]
    hi = w / 65536 ∧
    lo = w % 65536 ∧
    hi < 65536 ∧
    lo < 65536 ∧
    hi * 65536 + lo = w ∧
    alu (.add 64) [alu (.mulLo 64) [sumHi, 65536], sumLo] = sumHi * 65536 + sumLo := by
  dsimp only
  rw [shr32_exact hw (by decide), show (65535 : Nat) = 2 ^ 16 - 1 by decide,
    and32_mask_exact (k := 16) (by decide)]
  have hpow : (2 ^ 16 : Nat) = 65536 := by decide
  rw [hpow]
  refine ⟨rfl, rfl, by omega, by omega, by omega, ?_⟩
  rw [mulLo_lt (by omega), add_lt (by omega)]

/-- **Exact 3-Limb `10+11+11` Bit Decomposition in Lachesis `alu`**:
Refines `_sum_u32_exact_i64` (`hi = (x >> 22) & 1023`, `mid = (x >> 11) & 2047`,
`lo = x & 2047`) directly onto `Sampling.AscendSplitV.limbs3_recompose` for exact
FP32 summation of up to `4096` `u32` values. -/
theorem ascend_3limb_word_exact (x : Nat) (hx : x < 2 ^ 32) :
    let hi := alu (.and 32) [alu (.shr 32 false) [x, 22], 1023]
    let mid := alu (.and 32) [alu (.shr 32 false) [x, 11], 2047]
    let lo := alu (.and 32) [x, 2047]
    hi = (x / 4194304) % 1024 ∧
    mid = (x / 2048) % 2048 ∧
    lo = x % 2048 ∧
    hi < 1024 ∧
    mid < 2048 ∧
    lo < 2048 ∧
    hi * 4194304 + mid * 2048 + lo = x := by
  dsimp only
  rw [shr32_exact hx (by decide),
    show (1023 : Nat) = 2 ^ 10 - 1 by decide,
    and32_mask_exact (k := 10) (by decide),
    shr32_exact hx (by decide),
    show (2047 : Nat) = 2 ^ 11 - 1 by decide,
    and32_mask_exact (k := 11) (by decide),
    and32_mask_exact (k := 11) (by decide)]
  have h10 : (2 ^ 10 : Nat) = 1024 := by decide
  have h11 : (2 ^ 11 : Nat) = 2048 := by decide
  have h22 : (2 ^ 22 : Nat) = 4194304 := by decide
  rw [h10, h11, h22]
  refine ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩

/-- Ordinary (`seq = 3 * pos`) and verify (`seq = 3 * pos + 2`) Philox streams are disjoint. -/
theorem ascend_philox_stream_disjoint (pos₁ pos₂ : Nat) :
    3 * pos₁ ≠ 3 * pos₂ + 2 := by
  omega

end AscendSplitV
