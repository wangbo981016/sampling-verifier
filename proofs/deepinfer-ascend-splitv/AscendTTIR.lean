/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendPTX
import AscendText.K05CutoffFullTTIR

/-!
# Ascend-Native Split-V DeepInfer — Track-2 Real H910C `.ttir` Certificate (`AscendTTIR`)

Machine-checked static structure verification across ALL 13 real Ascend H910C
Triton `.ttir` artifacts (`ttir/00_norm_chunk.ttir` .. `ttir/09v_draw_verify.ttir`),
together with exact 1-to-1 correspondence against Track-1 B300 `.ptx`:

1. **Universal Byte-Level Absence (`no_getNumPrograms` & `no_atomic`)**:
   Via `scanTTIR_no_getNumPrograms` and `scanTTIR_no_atomic` (proved by structural
   induction on `List UInt8`), every one of the 13 verbatim H910C `.ttir` files
   contains ZERO occurrences of `"tt.get_num_programs"` and ZERO occurrences of
   `"tt.atomic"` (`tt.atomic_rmw`, `tt.atomic_cas`, etc.) at ANY byte offset.
2. **Exact 1-to-1 Track-1 / Track-2 Grid-Dimensionality Correspondence**:
   All 7 two-dimensional chunk/group kernels (`00, 04, 06, 07s, 07v, 08s, 08v`)
   satisfy `stats.pid = 2 ↔ ptx.sregs = [.ctaid .x, .ctaid .y, .tid .x]`;
   all 6 one-dimensional reduce/cutoff/draw kernels (`01, 02, 03, 05, 09s, 09v`)
   satisfy `stats.pid = 1 ↔ ptx.sregs = [.ctaid .x, .tid .x]`.
3. **64-Bit Global Indexing, Key Constants & Verify `part_q` Activation**:
   * Every kernel uses `i64` offsets (`≥ 27` occurrences, up to `875` in `09v`);
   * Chunk width `16384`, weight cap `2147483647`, hi/lo masks `65535` / `65536`,
     and 3-limb `10+11+11` masks `1023` / `2047` are verified in their exact kernels;
   * Verify-specialized H910C `.ttir` files exhibit strictly more `tt.store` and
     `tt.load` ops (`07v: 16 > 14` stores, `08v: 3 > 1` stores / `42 > 20` loads,
     `09v: 18 > 3` stores / `74 > 17` loads) for `part_q` / `part_q_cum` and
     paired rejection.
-/

namespace AscendSplitV
open Lachesis Lachesis.Front

/-- Paired Track-2 (real H910C `.ttir`) and Track-1 (B300 `.ptx`) kernel entry. -/
structure DualTrackEntry where
  kernelId : String
  funcSig : String
  ttir : String
  stats : TTIRStats
  ptx : KDecoded

/-- All 13 paired H910C `.ttir` ↔ B300 `.ptx` kernel variants. -/
noncomputable def all13Entries : List DualTrackEntry :=
  [ ⟨"00_norm_chunk", "tt.func public @_ascend_norm_chunk_kernel",
      normChunkTTIR, normChunkTTIRStats, normChunk.program⟩,
    ⟨"01_norm_reduce", "tt.func public @_ascend_norm_reduce_kernel",
      normReduceTTIR, normReduceTTIRStats, normReduce.program⟩,
    ⟨"02_topk_weights", "tt.func public @_ascend_topk_weights_kernel",
      topkWeightsTTIR, topkWeightsTTIRStats, topkWeights.program⟩,
    ⟨"03_cutoff_topk", "tt.func public @_ascend_cutoff_topk_kernel",
      cutoffTopkTTIR, cutoffTopkTTIRStats, cutoffTopk.program⟩,
    ⟨"04_sorted_parts", "tt.func public @_ascend_sorted_parts_kernel",
      sortedPartsTTIR, sortedPartsTTIRStats, sortedParts.program⟩,
    ⟨"05_cutoff_full", "tt.func public @_ascend_cutoff_full_kernel",
      cutoffFullTTIR, cutoffFullTTIRStats, cutoffFull.program⟩,
    ⟨"06_retained_chunk", "tt.func public @_ascend_retained_chunk_kernel",
      retainedChunkTTIR, retainedChunkTTIRStats, retainedChunk.program⟩,
    ⟨"07s_write_totals_sample", "tt.func public @_ascend_write_totals_chunk_kernel",
      writeTotalsSampleTTIR, writeTotalsSampleTTIRStats, writeTotalsSample.program⟩,
    ⟨"07v_write_totals_verify", "tt.func public @_ascend_write_totals_chunk_kernel",
      writeTotalsVerifyTTIR, writeTotalsVerifyTTIRStats, writeTotalsVerify.program⟩,
    ⟨"08s_sum_groups_sample", "tt.func public @_ascend_sum_groups_kernel",
      sumGroupsSampleTTIR, sumGroupsSampleTTIRStats, sumGroupsSample.program⟩,
    ⟨"08v_sum_groups_verify", "tt.func public @_ascend_sum_groups_kernel",
      sumGroupsVerifyTTIR, sumGroupsVerifyTTIRStats, sumGroupsVerify.program⟩,
    ⟨"09s_draw_sample", "tt.func public @_ascend_draw_or_verify_kernel",
      drawSampleTTIR, drawSampleTTIRStats, drawSample.program⟩,
    ⟨"09v_draw_verify", "tt.func public @_ascend_draw_or_verify_kernel",
      drawVerifyTTIR, drawVerifyTTIRStats, drawVerify.program⟩ ]

/-- The 10 paired entries of the `sample` pipeline. -/
noncomputable def sampleEntries : List DualTrackEntry :=
  [ ⟨"00_norm_chunk", "tt.func public @_ascend_norm_chunk_kernel",
      normChunkTTIR, normChunkTTIRStats, normChunk.program⟩,
    ⟨"01_norm_reduce", "tt.func public @_ascend_norm_reduce_kernel",
      normReduceTTIR, normReduceTTIRStats, normReduce.program⟩,
    ⟨"02_topk_weights", "tt.func public @_ascend_topk_weights_kernel",
      topkWeightsTTIR, topkWeightsTTIRStats, topkWeights.program⟩,
    ⟨"03_cutoff_topk", "tt.func public @_ascend_cutoff_topk_kernel",
      cutoffTopkTTIR, cutoffTopkTTIRStats, cutoffTopk.program⟩,
    ⟨"04_sorted_parts", "tt.func public @_ascend_sorted_parts_kernel",
      sortedPartsTTIR, sortedPartsTTIRStats, sortedParts.program⟩,
    ⟨"05_cutoff_full", "tt.func public @_ascend_cutoff_full_kernel",
      cutoffFullTTIR, cutoffFullTTIRStats, cutoffFull.program⟩,
    ⟨"06_retained_chunk", "tt.func public @_ascend_retained_chunk_kernel",
      retainedChunkTTIR, retainedChunkTTIRStats, retainedChunk.program⟩,
    ⟨"07s_write_totals_sample", "tt.func public @_ascend_write_totals_chunk_kernel",
      writeTotalsSampleTTIR, writeTotalsSampleTTIRStats, writeTotalsSample.program⟩,
    ⟨"08s_sum_groups_sample", "tt.func public @_ascend_sum_groups_kernel",
      sumGroupsSampleTTIR, sumGroupsSampleTTIRStats, sumGroupsSample.program⟩,
    ⟨"09s_draw_sample", "tt.func public @_ascend_draw_or_verify_kernel",
      drawSampleTTIR, drawSampleTTIRStats, drawSample.program⟩ ]

/-- The 10 paired entries of the `verify` pipeline. -/
noncomputable def verifyEntries : List DualTrackEntry :=
  [ ⟨"00_norm_chunk", "tt.func public @_ascend_norm_chunk_kernel",
      normChunkTTIR, normChunkTTIRStats, normChunk.program⟩,
    ⟨"01_norm_reduce", "tt.func public @_ascend_norm_reduce_kernel",
      normReduceTTIR, normReduceTTIRStats, normReduce.program⟩,
    ⟨"02_topk_weights", "tt.func public @_ascend_topk_weights_kernel",
      topkWeightsTTIR, topkWeightsTTIRStats, topkWeights.program⟩,
    ⟨"03_cutoff_topk", "tt.func public @_ascend_cutoff_topk_kernel",
      cutoffTopkTTIR, cutoffTopkTTIRStats, cutoffTopk.program⟩,
    ⟨"04_sorted_parts", "tt.func public @_ascend_sorted_parts_kernel",
      sortedPartsTTIR, sortedPartsTTIRStats, sortedParts.program⟩,
    ⟨"05_cutoff_full", "tt.func public @_ascend_cutoff_full_kernel",
      cutoffFullTTIR, cutoffFullTTIRStats, cutoffFull.program⟩,
    ⟨"06_retained_chunk", "tt.func public @_ascend_retained_chunk_kernel",
      retainedChunkTTIR, retainedChunkTTIRStats, retainedChunk.program⟩,
    ⟨"07v_write_totals_verify", "tt.func public @_ascend_write_totals_chunk_kernel",
      writeTotalsVerifyTTIR, writeTotalsVerifyTTIRStats, writeTotalsVerify.program⟩,
    ⟨"08v_sum_groups_verify", "tt.func public @_ascend_sum_groups_kernel",
      sumGroupsVerifyTTIR, sumGroupsVerifyTTIRStats, sumGroupsVerify.program⟩,
    ⟨"09v_draw_verify", "tt.func public @_ascend_draw_or_verify_kernel",
      drawVerifyTTIR, drawVerifyTTIRStats, drawVerify.program⟩ ]

/-- **Track-2 Unified Real H910C `.ttir` Certificate & Track-1/Track-2 1-to-1 Correspondence**. -/
theorem ascend_ttir_all13_certified :
    all13Entries.length = 13 ∧
    sampleEntries.length = 10 ∧
    verifyEntries.length = 10 ∧
    (∀ e ∈ all13Entries,
      TTIRCertified e.ttir e.funcSig e.stats ∧
      (e.stats.pid = 2 ↔ e.ptx.sregs = [.ctaid .x, .ctaid .y, .tid .x]) ∧
      (e.stats.pid = 1 ↔ e.ptx.sregs = [.ctaid .x, .tid .x])) ∧
    -- Key algorithmic constants across real H910C `.ttir` files
    (0 < normChunkTTIRStats.c16384 ∧
     0 < normReduceTTIRStats.c16384 ∧
     0 < cutoffTopkTTIRStats.c16384 ∧
     0 < sortedPartsTTIRStats.c16384 ∧
     0 < cutoffFullTTIRStats.c16384 ∧
     0 < retainedChunkTTIRStats.c16384 ∧
     0 < writeTotalsSampleTTIRStats.c16384 ∧
     0 < writeTotalsVerifyTTIRStats.c16384 ∧
     0 < drawSampleTTIRStats.c16384 ∧
     0 < drawVerifyTTIRStats.c16384 ∧
     0 < writeTotalsSampleTTIRStats.c2147483647 ∧
     0 < writeTotalsVerifyTTIRStats.c2147483647 ∧
     0 < drawSampleTTIRStats.c2147483647 ∧
     0 < drawVerifyTTIRStats.c2147483647 ∧
     0 < writeTotalsSampleTTIRStats.c65535 ∧
     0 < writeTotalsVerifyTTIRStats.c65535 ∧
     0 < sumGroupsSampleTTIRStats.c65536 ∧
     0 < sumGroupsVerifyTTIRStats.c65536 ∧
     0 < sortedPartsTTIRStats.c1023 ∧ 0 < sortedPartsTTIRStats.c2047 ∧
     0 < cutoffFullTTIRStats.c1023 ∧ 0 < cutoffFullTTIRStats.c2047 ∧
     0 < drawSampleTTIRStats.c1023 ∧ 0 < drawSampleTTIRStats.c2047 ∧
     0 < drawVerifyTTIRStats.c1023 ∧ 0 < drawVerifyTTIRStats.c2047) ∧
    -- Exact verify-path `part_q` store & load increases in real H910C `.ttir`
    (writeTotalsSampleTTIRStats.stores < writeTotalsVerifyTTIRStats.stores ∧
     writeTotalsSampleTTIRStats.loads < writeTotalsVerifyTTIRStats.loads ∧
     sumGroupsSampleTTIRStats.stores < sumGroupsVerifyTTIRStats.stores ∧
     sumGroupsSampleTTIRStats.loads < sumGroupsVerifyTTIRStats.loads ∧
     drawSampleTTIRStats.stores < drawVerifyTTIRStats.stores ∧
     drawSampleTTIRStats.loads < drawVerifyTTIRStats.loads) := by
  refine ⟨rfl, rfl, rfl, ?_, by decide, by decide⟩
  intro e he
  simp only [all13Entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨normChunk_ttir_certified, by simp [normChunkTTIRStats, normChunk_sregs],
      by simp [normChunkTTIRStats, normChunk_sregs]⟩
  · exact ⟨normReduce_ttir_certified, by simp [normReduceTTIRStats, normReduce_sregs],
      by simp [normReduceTTIRStats, normReduce_sregs]⟩
  · exact ⟨topkWeights_ttir_certified, by simp [topkWeightsTTIRStats, topkWeights_sregs],
      by simp [topkWeightsTTIRStats, topkWeights_sregs]⟩
  · exact ⟨cutoffTopk_ttir_certified, by simp [cutoffTopkTTIRStats, cutoffTopk_sregs],
      by simp [cutoffTopkTTIRStats, cutoffTopk_sregs]⟩
  · exact ⟨sortedParts_ttir_certified, by simp [sortedPartsTTIRStats, sortedParts_sregs],
      by simp [sortedPartsTTIRStats, sortedParts_sregs]⟩
  · exact ⟨cutoffFull_ttir_certified, by simp [cutoffFullTTIRStats, cutoffFull_sregs],
      by simp [cutoffFullTTIRStats, cutoffFull_sregs]⟩
  · exact ⟨retainedChunk_ttir_certified, by simp [retainedChunkTTIRStats, retainedChunk_sregs],
      by simp [retainedChunkTTIRStats, retainedChunk_sregs]⟩
  · exact ⟨writeTotalsSample_ttir_certified, by simp [writeTotalsSampleTTIRStats, writeTotalsSample_sregs],
      by simp [writeTotalsSampleTTIRStats, writeTotalsSample_sregs]⟩
  · exact ⟨writeTotalsVerify_ttir_certified, by simp [writeTotalsVerifyTTIRStats, writeTotalsVerify_sregs],
      by simp [writeTotalsVerifyTTIRStats, writeTotalsVerify_sregs]⟩
  · exact ⟨sumGroupsSample_ttir_certified, by simp [sumGroupsSampleTTIRStats, sumGroupsSample_sregs],
      by simp [sumGroupsSampleTTIRStats, sumGroupsSample_sregs]⟩
  · exact ⟨sumGroupsVerify_ttir_certified, by simp [sumGroupsVerifyTTIRStats, sumGroupsVerify_sregs],
      by simp [sumGroupsVerifyTTIRStats, sumGroupsVerify_sregs]⟩
  · exact ⟨drawSample_ttir_certified, by simp [drawSampleTTIRStats, drawSample_sregs],
      by simp [drawSampleTTIRStats, drawSample_sregs]⟩
  · exact ⟨drawVerify_ttir_certified, by simp [drawVerifyTTIRStats, drawVerify_sregs],
      by simp [drawVerifyTTIRStats, drawVerify_sregs]⟩

end AscendSplitV
