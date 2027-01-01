/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendPTX
import AscendTTIR
import Sampling.AscendSplitV
import Sampling.SplitV
import Sampling.EndToEnd
import Sampling.Marginal
import Sampling.ErrorBudget
import Sampling.IntegerBounds
import Sampling.TwoLevel
import Sampling.Packing

/-!
# Ascend-Native Split-V DeepInfer — Dual-Track End-to-End Composition

Composes the complete 10-kernel / 13-variant Ascend-native Split-V DeepInfer
formal verification stack (`V = 163840`, `CHUNK_V = 16384`, `S = 10` splits,
`G = 2048` groups, `SLOTS = 128`, `NORM_BLOCK = 8192`, `BLOCK_V = 4096`,
`K_FAST = 1024`) across three verified layers:

* **Layer-1 Track 1 (`AscendPTX`)**: Full Lachesis 4.37 white-box decode & hygiene
  on all 13 B300 Triton `.ptx` variants (`enable_fp_fusion=False, num_warps=1`,
  `unfused = 0`, `guardedUni = 0`, `sm_103a`, `.reqntid (32,1,1)`, ZERO atomics of
  any kind, ZERO grid/cluster sync, ZERO `div.approx`/`rcp.approx`, ZERO `approx`
  of any kind on `08s/08v/09s/09v`, ZERO `nctaid`, `part_q` verify store increases,
  and Lachesis `alu` word-level refinement for 64-bit offsets, `2147483647` cap,
  `hi16`/`lo16`, and `10+11+11` 3-limb decompositions).
* **Layer-1 Track 2 (`AscendTTIR`)**: Pure-kernel linear byte-level proof across
  all 13 real Ascend H910C `.ttir` artifacts (`0` `tt.get_num_programs` and `0`
  `tt.atomic*` at every byte offset, `i64` offsets, `16384`/`2147483647`/
  `65535`/`65536`/`1023`/`2047` constants, `part_q` verify store/load increases,
  and exact 13/13 Track-1/Track-2 grid-dimensionality correspondence).
* **Layer-2 (`Sampling.AscendSplitV` + `Sampling.SplitV` + `Sampling.EndToEnd` +
  `Sampling.Marginal`)**: Permutation-invariant value-only top-k/top-p cutoff,
  direct probability quantization (`exp(x - m) / z`), exact `hi16`/`lo16` group
  sum, exact 3-limb `10+11+11` FP32 `u32` reduction up to `N = 4096`, end-to-end
  TV-error bound over `[0, cutoff (2^32 - 1) Z)`, zero-weight/padding-slot exclusion,
  exact speculative `Sampling.Marginal.target_marginal`, and `rl-bitwise` batch
  invariance.
-/

namespace AscendSplitV.EndToEnd

open Finset Lachesis Lachesis.Front AscendSplitV Sampling.AscendSplitV Sampling.SplitV
open Sampling.Packing Sampling.IntegerBounds

/-! ## 1. Unified Dual-Track All-13 Certificate -/

/-- **Unified Dual-Track All-13 Certificate (Track 1 B300 PTX × Track 2 Real H910C TTIR)**:
Simultaneously establishes full Lachesis 4.37 PTX hygiene, real H910C `.ttir` universal
byte-level absence of `tt.get_num_programs` and `tt.atomic`, exact 13/13 Track-1/Track-2
grid correspondence, verify-path `part_q` activation on both tracks, and Lachesis `alu`
word-level refinement for 64-bit offsets, weight cap, `hi16`/`lo16`, and `10+11+11` limbs. -/
theorem ascend_all13_dual_track_certificate
    (rowOffset localRow w x sumHi sumLo : Nat)
    (hroff : rowOffset < 2 ^ 31) (hlr : localRow < 2 ^ 32)
    (hbound : rowOffset + localRow < 1000000)
    (hw : w < 2 ^ 32) (hx : x < 2 ^ 32)
    (hHi : sumHi < 2 ^ 24) (hLo : sumLo < 2 ^ 24) :
    -- (1) Track 1: All 13 B300 PTX decoded, hygienic, zero atomics, zero `div.approx`, zero `nctaid`
    (all13Programs.length = 13 ∧
      (∀ d ∈ all13Programs,
        Hygienic d ∧ AscendTritonABI d ∧
        matchingPCs isAnyAtom d.body = [] ∧
        matchingPCs isGridOrClusterSync d.body = [] ∧
        matchingPCs isDivOrRcpApprox d.body = [] ∧
        d.body.all (branchTargetInBounds d.body.length) = true ∧
        d.body.any is64BitAlu = true) ∧
      (∀ d ∈ drawAndSumPrograms, matchingPCs isAnyApprox d.body = [])) ∧
    -- (2) Track 2: All 13 real H910C `.ttir` certified + 13/13 Track-1/Track-2 correspondence
    (all13Entries.length = 13 ∧
      (∀ e ∈ all13Entries,
        TTIRCertified e.ttir e.funcSig e.stats ∧
        (e.stats.pid = 2 ↔ e.ptx.sregs = [.ctaid .x, .ctaid .y, .tid .x]) ∧
        (e.stats.pid = 1 ↔ e.ptx.sregs = [.ctaid .x, .tid .x]))) ∧
    -- (3) Verify-path `part_q` activation on BOTH Track-1 PTX and Track-2 H910C TTIR
    ((writeTotalsSample.program.body.countP isGlobalStore <
        writeTotalsVerify.program.body.countP isGlobalStore ∧
      sumGroupsSample.program.body.countP isGlobalStore <
        sumGroupsVerify.program.body.countP isGlobalStore ∧
      drawSample.program.body.countP isGlobalStore <
        drawVerify.program.body.countP isGlobalStore) ∧
     (writeTotalsSampleTTIRStats.stores < writeTotalsVerifyTTIRStats.stores ∧
      sumGroupsSampleTTIRStats.stores < sumGroupsVerifyTTIRStats.stores ∧
      drawSampleTTIRStats.stores < drawVerifyTTIRStats.stores)) ∧
    -- (4) Exact Lachesis `alu` word-level refinement: 64-bit offsets, cap, hi/lo, 3-limb
    ((alu (.mulLo 64) [rowOffset + localRow, rowBytes] = (rowOffset + localRow) * rowBytes ∧
      (rowOffset + localRow) * rowBytes < 2 ^ 63) ∧
     (alu (.min 32 false) [w, 2147483647] = min w 2147483647 ∧
      alu (.min 32 false) [w, 2147483647] < 2 ^ 31) ∧
     (alu (.shr 32 false) [w, 16] * 65536 + alu (.and 32) [w, 65535] = w ∧
      alu (.add 64) [alu (.mulLo 64) [sumHi, 65536], sumLo] = sumHi * 65536 + sumLo) ∧
     (alu (.and 32) [alu (.shr 32 false) [x, 22], 1023] * 4194304 +
        alu (.and 32) [alu (.shr 32 false) [x, 11], 2047] * 2048 +
        alu (.and 32) [x, 2047] = x)) := by
  have hptx := ascend_ptx_all13_hygiene
  have hpq := ascend_ptx_verify_partq_and_immediates
  have httir := ascend_ttir_all13_certified
  have hrow := ascend_global_row_int64_exact rowOffset localRow hroff hlr hbound
  have hcap := ascend_prob_weight_cap_exact w hw
  have hhilo := ascend_hi16_lo16_word_exact w hw sumHi sumLo hHi hLo
  have h3l := ascend_3limb_word_exact x hx
  refine ⟨⟨hptx.1, hptx.2.2.2.1, fun d hd => (hptx.2.2.2.2.1 d hd).2.2.1⟩,
    ⟨httir.1, httir.2.2.2.1⟩,
    ⟨⟨hpq.1, hpq.2.1, hpq.2.2.1⟩,
      ⟨httir.2.2.2.2.2.1, httir.2.2.2.2.2.2.2.1, httir.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨⟨hrow.2.1, hrow.2.2⟩, hcap, ⟨hhilo.2.2.2.2.1, hhilo.2.2.2.2.2⟩, h3l.2.2.2.2.2.2⟩⟩

/-! ## 2. Ordinary Sampling End-to-End (Stages 0–9 → TV Error, Support, `rl-bitwise`) -/

/-- **Full Ordinary Ascend-Native Split-V End-to-End Theorem (`sample` Stages 0–9)**:
Composes Track 1 (`AscendPTX`), Track 2 (`AscendTTIR`), `Sampling.AscendSplitV`,
`Sampling.SplitV`, and `Sampling.EndToEnd.end_to_end_two_level`:
1. **Track 1 & Track 2 Hygiene**: all 10 `sample` launches verified on both B300 PTX
   and real H910C `.ttir`;
2. **Stage 0–1 (`norm_chunk` + `norm_reduce`)**: exact 10-split chunked softmax over
   `V = 163840`, `CHUNK_V = 16384`, `S = 10`;
3. **Stages 2–5 (permutation-invariant value-only cutoff)**: any two descending sorts
   of identical logits yield identical sorted values and identical value-only cutoffs;
4. **Stages 7–8 (`write_totals_chunk` + `sum_groups`)**: exact `hi16`/`lo16` 10-split
   recombination equals full single-CTA group total `fullGroupTotal wNat 163840 2048 80 g`;
5. **Stage 9 (`draw_sample`) 3-limb FP32 exactness & TV-Error Bound**:
   * `_sum_u32_3limb` matches exact `Nat` sum over all `N ≤ 4096` `u32` values;
   * Over Philox rejection-modulo domain `[0, cutoff (2^32 - 1) Z)`, for EVERY token
     event `s : Finset (Fin n)`:
     `|chance (fun x => sel (x % Z)) (cutoff (2^32 - 1) Z) s - idealProb(s)| ≤ totalBudget / idealZ`;
6. **Zero-Weight & Padding-Slot Exclusion** + **`rl-bitwise` Batch-Size Invariance**. -/
theorem ascend_ordinary_end_to_end
    {n : Nat} (hn : n ≤ vocabSize)
    (a : Fin n → Sampling.ErrorBudget.Atom) (m β z B eb : ℝ)
    (hz : 0 < z) (hinv : |B - β| ≤ eb)
    (hvalid : ∀ i, Sampling.ErrorBudget.Valid m (-Real.log z) B (a i))
    (hsmall : ∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i) <
      ∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))
    (hheadroom : (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) +
      ∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i) < 2)
    (w : Fin n → Nat)
    (hlayout : Sampling.EndToEnd.LayoutOK a (place numGroups numSlots w))
    (xLogits mChunk : Nat → ℝ) (M invT : ℝ)
    (wNat : Nat → Nat) (hw_u32 : ∀ g, ∀ s < 10, chunkGroupTotal wNat 163840 2048 8 s g < 2 ^ 32)
    (N : Nat) (hN : N ≤ 4096) (uVals : Nat → Nat) (hu_u32 : ∀ i < N, uVals i < 2 ^ 32)
    {RowData ChunkOut RowOut : Type*}
    (stage1 : RowData → Nat → ChunkOut)
    (stage2 : (Nat → ChunkOut) → Nat → RowOut)
    {B₁ B₂ : Nat} (batch₁ : Fin B₁ → RowData) (batch₂ : Fin B₂ → RowData)
    (r₁ : Fin B₁) (r₂ : Fin B₂) (hrow : batch₁ r₁ = batch₂ r₂) :
    let gs := place numGroups numSlots w
    let Z := Sampling.Layout.total gs
    let sel := fun r => Sampling.TwoLevel.token numGroups
      (Sampling.TwoLevel.execute Sampling.TwoLevel.cuda Sampling.TwoLevel.cuda gs r)
    -- (1) Dual-track 10-stage sample pipeline certified (B300 PTX + H910C TTIR)
    (samplePrograms.length = 10 ∧ sampleEntries.length = 10 ∧
      matchingPCs isAnyApprox sumGroupsSample.program.body = [] ∧
      matchingPCs isAnyApprox drawSample.program.body = []) ∧
    -- (2) Stage 0–1 exact 10-split chunked softmax
    (∑ s ∈ range 10,
      Real.exp ((mChunk s - M) * invT) * chunkExpSum xLogits mChunk invT 163840 16384 s =
      ∑ i ∈ range 163840, Real.exp ((xLogits i - M) * invT)) ∧
    -- (3) Stages 2–5 permutation-invariant value-only cutoff
    (∀ (k : Nat) (f : Fin k → ℝ) (extractor : (Fin k → ℝ) → ℝ × Nat)
      (σ τ : Equiv.Perm (Fin k)),
      Antitone (f ∘ σ) → Antitone (f ∘ τ) →
        extractor (f ∘ σ) = extractor (f ∘ τ)) ∧
    -- (4) Stages 7–8 exact `hi16`/`lo16` 10-split group total sum
    (∀ g,
      (∑ s ∈ range 10, hi16 (chunkGroupTotal wNat 163840 2048 8 s g)) * 65536 +
        ∑ s ∈ range 10, lo16 (chunkGroupTotal wNat 163840 2048 8 s g) =
      fullGroupTotal wNat 163840 2048 80 g) ∧
    -- (5) Stage 9 exact 3-limb `10+11+11` FP32 `u32` reduction up to `N ≤ 4096`
    ((∀ k ≤ N, ∑ i ∈ range k, limbHi (uVals i) < 2 ^ 24) ∧
      (∀ k ≤ N, ∑ i ∈ range k, limbMid (uVals i) < 2 ^ 24) ∧
      (∀ k ≤ N, ∑ i ∈ range k, limbLo (uVals i) < 2 ^ 24) ∧
      (∑ i ∈ range N, limbHi (uVals i)) * 2 ^ 22 +
        (∑ i ∈ range N, limbMid (uVals i)) * 2 ^ 11 +
        (∑ i ∈ range N, limbLo (uVals i)) = ∑ i ∈ range N, uVals i) ∧
    -- (6) End-to-end TV-error bound over `[0, cutoff (2^32 - 1) Z)` & positive support
    (0 < Z ∧ Z < 2 ^ 32 ∧
      (∀ s : Finset (Fin n),
        |Sampling.EndToEnd.chance (fun x => sel (x % Z)) (cutoff (2 ^ 32 - 1) Z) s -
          (∑ i ∈ s, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i)) /
            (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))| ≤
          (∑ i, Sampling.ErrorBudget.budget m β (-Real.log z) B eb (a i)) /
            (∑ i, Sampling.ErrorBudget.idealMass m β (-Real.log z) (a i))) ∧
      (∀ r < Z, ∃ id : Fin n, sel r = some id.val ∧ id.val < vocabSize ∧ 0 < w id)) ∧
    -- (7) `rl-bitwise` batch-size invariance
    (stage2 (fun s => stage1 (batch₁ r₁) s) (splitCount vocabSize chunkWidth) =
      stage2 (fun s => stage1 (batch₂ r₂) s) (splitCount vocabSize chunkWidth)) := by
  intro gs Z sel
  have hptx := ascend_ptx_all13_hygiene
  have httir := ascend_ttir_all13_certified
  have h3l := sum_u32_3limb_fp32_exact uVals hN hu_u32
  have hcomp := ascend_splitV_end_to_end_compose a m β z B eb hz hinv hvalid hsmall hheadroom w
    hlayout (fun _ => 0) (fun _ => 0) 0 1 (Sampling.Marginal.Path.leaf 0)
    (by simp [Sampling.Marginal.valid]) stage1 stage2 batch₁ batch₂ r₁ r₂ hrow
  have hsg := (hptx.2.2.2.2.1 sumGroupsSample.program (by simp [drawAndSumPrograms])).2.2.1
  have hds := (hptx.2.2.2.2.1 drawSample.program (by simp [drawAndSumPrograms])).2.2.1
  refine ⟨⟨hptx.2.1, httir.2.1, hsg, hds⟩,
    chunk_online_softmax_exact xLogits mChunk M invT (by decide) (by decide),
    fun k f extractor σ τ hσ hτ => value_only_cutoff_perm_invariant f extractor σ τ hσ hτ,
    fun g => sum_groups_hilo_eq_fullGroupTotal wNat 163840 2048 8 10 g (by decide) (by decide) (hw_u32 g),
    ⟨fun k hk => (h3l.1 k hk).2, fun k hk => (h3l.2.1 k hk).2, fun k hk => (h3l.2.2.1 k hk).2,
      h3l.2.2.2.1⟩,
    ⟨hcomp.2.1.1, hcomp.2.1.2.1, hcomp.2.1.2.2, fun r hr => ?_⟩,
    hcomp.1.2⟩
  obtain ⟨id, hsel, hwpos⟩ := hcomp.2.2.1 r hr
  exact ⟨id, hsel, lt_of_lt_of_le id.isLt hn, hwpos⟩

/-! ## 3. Speculative Verification End-to-End (Stages 0–9 → `target_marginal` & Support) -/

/-- **Full Speculative Ascend-Native Split-V Verification End-to-End Theorem (`verify` Stages 0–9)**:
Composes Track-1 B300 PTX (`07v`, `08v`, `09v`), Track-2 real H910C `.ttir` (`07v`, `08v`, `09v`),
`Sampling.AscendSplitV` (`hi16`/`lo16` on both `pW` and `qW`, 3-limb FP32 exactness), Philox
stream disjointness (`3 * pos₁ ≠ 3 * pos₂ + 2`), and exact `Sampling.Marginal.target_marginal`. -/
theorem ascend_verify_end_to_end
    (pW qW : Nat → Nat)
    (hp_u32 : ∀ g, ∀ s < 10, chunkGroupTotal pW 163840 2048 8 s g < 2 ^ 32)
    (hq_u32 : ∀ g, ∀ s < 10, chunkGroupTotal qW 163840 2048 8 s g < 2 ^ 32)
    (P Q : Nat → Nat) (bot top : Int) (tree : Sampling.Marginal.Path)
    (htree : Sampling.Marginal.valid P Q bot top tree 0 0)
    (pos₁ pos₂ zp qx : Nat)
    (hzp : 0 < zp) (hzp_lt : zp ≤ 2 ^ 32 - 1)
    (hqx : 0 < qx) (hqx_lt : qx ≤ 2 ^ 64 - 1)
    {RowData ChunkOut RowOut : Type*}
    (stage1 : RowData → Nat → ChunkOut)
    (stage2 : (Nat → ChunkOut) → Nat → RowOut)
    {B₁ B₂ : Nat} (batch₁ : Fin B₁ → RowData) (batch₂ : Fin B₂ → RowData)
    (r₁ : Fin B₁) (r₂ : Fin B₂) (hrow : batch₁ r₁ = batch₂ r₂) :
    -- (1) Dual-track 10-stage verify pipeline & `part_q` store activation (PTX + H910C TTIR)
    (verifyPrograms.length = 10 ∧ verifyEntries.length = 10 ∧
      matchingPCs isAnyApprox sumGroupsVerify.program.body = [] ∧
      matchingPCs isAnyApprox drawVerify.program.body = [] ∧
      writeTotalsSample.program.body.countP isGlobalStore <
        writeTotalsVerify.program.body.countP isGlobalStore ∧
      sumGroupsSample.program.body.countP isGlobalStore <
        sumGroupsVerify.program.body.countP isGlobalStore ∧
      drawSample.program.body.countP isGlobalStore <
        drawVerify.program.body.countP isGlobalStore ∧
      writeTotalsSampleTTIRStats.stores < writeTotalsVerifyTTIRStats.stores ∧
      sumGroupsSampleTTIRStats.stores < sumGroupsVerifyTTIRStats.stores ∧
      drawSampleTTIRStats.stores < drawVerifyTTIRStats.stores) ∧
    -- (2) Exact `hi16`/`lo16` 10-split group total sums for BOTH `part_p` and `part_q`
    ((∀ g,
        (∑ s ∈ range 10, hi16 (chunkGroupTotal pW 163840 2048 8 s g)) * 65536 +
          ∑ s ∈ range 10, lo16 (chunkGroupTotal pW 163840 2048 8 s g) =
        fullGroupTotal pW 163840 2048 80 g) ∧
     (∀ g,
        (∑ s ∈ range 10, hi16 (chunkGroupTotal qW 163840 2048 8 s g)) * 65536 +
          ∑ s ∈ range 10, lo16 (chunkGroupTotal qW 163840 2048 8 s g) =
        fullGroupTotal qW 163840 2048 80 g)) ∧
    -- (3) Exact speculative target marginal preservation (`Sampling.Marginal.target_marginal`)
    (∀ A : Nat → Bool,
      Sampling.Marginal.charge A (fun x => min (P x) (Q x)) tree +
        (∑ h ∈ Ico bot top,
          Sampling.Pairing.paid A (tree.atHeight h) (decide (0 > h)) (decide (0 > h))) =
        Sampling.Marginal.charge A P tree) ∧
    -- (4) Philox stream disjointness (`3 * pos₁ ≠ 3 * pos₂ + 2`) & rejection-modulo uniformity
    (3 * pos₁ ≠ 3 * pos₂ + 2 ∧
      cutoff (2 ^ 32 - 1) zp % zp = 0 ∧ 0 < cutoff (2 ^ 32 - 1) zp ∧
      cutoff (2 ^ 64 - 1) qx % qx = 0 ∧ 0 < cutoff (2 ^ 64 - 1) qx) ∧
    -- (5) `rl-bitwise` batch-size invariance
    (stage2 (fun s => stage1 (batch₁ r₁) s) (splitCount vocabSize chunkWidth) =
      stage2 (fun s => stage1 (batch₂ r₂) s) (splitCount vocabSize chunkWidth)) := by
  have hptx := ascend_ptx_all13_hygiene
  have hpq := ascend_ptx_verify_partq_and_immediates
  have httir := ascend_ttir_all13_certified
  have hsgv := (hptx.2.2.2.2.1 sumGroupsVerify.program (by simp [drawAndSumPrograms])).2.2.1
  have hdv := (hptx.2.2.2.2.1 drawVerify.program (by simp [drawAndSumPrograms])).2.2.1
  refine ⟨⟨hptx.2.2.1, httir.2.2.1, hsgv, hdv,
      hpq.1, hpq.2.1, hpq.2.2.1,
      httir.2.2.2.2.2.1, httir.2.2.2.2.2.2.2.1, httir.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨fun g => sum_groups_hilo_eq_fullGroupTotal pW 163840 2048 8 10 g (by decide) (by decide) (hp_u32 g),
      fun g => sum_groups_hilo_eq_fullGroupTotal qW 163840 2048 8 10 g (by decide) (by decide) (hq_u32 g)⟩,
    fun A => Sampling.Marginal.target_marginal P Q A bot top tree htree,
    ⟨seq_separate pos₁ pos₂,
      Nat.mul_mod_left _ _, Nat.mul_pos (Nat.div_pos hzp_lt hzp) hzp,
      Nat.mul_mod_left _ _, Nat.mul_pos (Nat.div_pos hqx_lt hqx) hqx⟩,
    splitV_row_batch_invariant 163840 16384 stage1 stage2 batch₁ batch₂ r₁ r₂ hrow⟩

/-! ## 4. Concrete Machine-Checked End-to-End Non-Vacuity Witness -/

/-- **Concrete End-to-End Non-Vacuity Witness**:
Simultaneously instantiates Track 1 (all 13 B300 PTX), Track 2 (all 13 real H910C `.ttir`
and verify store deltas), wide `> 2^31` 64-bit row offset `4096 * 655360 = 2,684,354,560`,
`min.u32 2147483647` cap, `hi16`/`lo16` on `0x80000001`, 3-limb `10+11+11` on `0xFFFFFFFF`,
Philox `3 * 17 ≠ 3 * 17 + 2`, and `Sampling.AscendSplitV.ascend_splitV_nonvacuous`. -/
theorem ascend_end_to_end_nonvacuous :
    (all13Programs.length = 13 ∧ all13Entries.length = 13 ∧
      writeTotalsSampleTTIRStats.stores = 14 ∧ writeTotalsVerifyTTIRStats.stores = 16 ∧
      sumGroupsSampleTTIRStats.stores = 1 ∧ sumGroupsVerifyTTIRStats.stores = 3 ∧
      drawSampleTTIRStats.stores = 3 ∧ drawVerifyTTIRStats.stores = 18) ∧
    (2 ^ 31 < 4096 * rowBytes ∧
      alu (.mulLo 64) [4096, rowBytes] = 4096 * rowBytes ∧
      alu (.min 32 false) [3000000000, 2147483647] = 2147483647 ∧
      alu (.shr 32 false) [2147483649, 16] * 65536 + alu (.and 32) [2147483649, 65535] = 2147483649 ∧
      alu (.and 32) [alu (.shr 32 false) [4294967295, 22], 1023] * 4194304 +
        alu (.and 32) [alu (.shr 32 false) [4294967295, 11], 2047] * 2048 +
        alu (.and 32) [4294967295, 2047] = 4294967295 ∧
      3 * 17 ≠ 3 * 17 + 2) ∧
    (directProb 5.0 5.0 1.0 1 = 1 ∧
      directProb 5.0 5.0 1.0 2 = 1 / 2 ∧
      directProb 5.0 5.0 1.0 4 = 1 / 4) := by
  have hwide := ascend_wide_offset_gt_2pow31
  have hcap := (ascend_prob_weight_cap_exact 3000000000 (by decide)).1
  have hhilo := (ascend_hi16_lo16_word_exact 2147483649 (by decide) 0 0 (by decide) (by decide)).2.2.2.2.1
  have h3l := (ascend_3limb_word_exact 4294967295 (by decide)).2.2.2.2.2.2
  have hl2 := Sampling.AscendSplitV.ascend_splitV_nonvacuous
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hwide.1, hwide.2, by simpa using hcap, hhilo, h3l, by decide⟩,
    ⟨hl2.1, hl2.2.1, hl2.2.2.1⟩⟩

#print axioms ascend_all13_dual_track_certificate
#print axioms ascend_ordinary_end_to_end
#print axioms ascend_verify_end_to_end
#print axioms ascend_end_to_end_nonvacuous

end AscendSplitV.EndToEnd
