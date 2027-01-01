/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `06_retained_chunk`. -/
def retainedChunk : String := include_str "../ptx/06_retained_chunk.ptx"
decode_kernel retainedChunk

/-- Sanitized H910C Triton `.ttir` for `06_retained_chunk`. -/
def retainedChunkTTIR : String := include_str "../ttir/06_retained_chunk.ttir"

def retainedChunkTTIRStats : TTIRStats := ⟨8888, 0, 2, 0, 4, 6, 38, 10, 0, 0, 0, 0, 0⟩

theorem retainedChunk_certified : Certified retainedChunk retainedChunk.program :=
  ⟨retainedChunk.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem retainedChunk_clean :
    retainedChunk.program.body.all (isCleanNoAtomOp retainedChunk.program.body.length) = true := by
  rw [retainedChunk.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem retainedChunk_sregs : retainedChunk.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem retainedChunk_has_i64 : retainedChunk.program.body.any is64BitAlu = true := by
  rw [retainedChunk.body, List.any_map]
  decide +kernel

theorem retainedChunk_ttir_stats : scanTTIR retainedChunkTTIR = retainedChunkTTIRStats := by
  decide +kernel

theorem retainedChunk_ttir_certified :
    TTIRCertified retainedChunkTTIR "tt.func public @_ascend_retained_chunk_kernel" retainedChunkTTIRStats :=
  mkTTIRCertified retainedChunk_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
