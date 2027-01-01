/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `00_norm_chunk`. -/
def normChunk : String := include_str "../ptx/00_norm_chunk.ptx"
decode_kernel normChunk

/-- Sanitized H910C Triton `.ttir` for `00_norm_chunk`. -/
def normChunkTTIR : String := include_str "../ttir/00_norm_chunk.ttir"

def normChunkTTIRStats : TTIRStats := ⟨6885, 0, 2, 0, 2, 2, 30, 10, 0, 0, 0, 0, 0⟩

theorem normChunk_certified : Certified normChunk normChunk.program :=
  ⟨normChunk.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem normChunk_clean :
    normChunk.program.body.all (isCleanNoAtomOp normChunk.program.body.length) = true := by
  rw [normChunk.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem normChunk_sregs : normChunk.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem normChunk_has_i64 : normChunk.program.body.any is64BitAlu = true := by
  rw [normChunk.body, List.any_map]
  decide +kernel

theorem normChunk_ttir_stats : scanTTIR normChunkTTIR = normChunkTTIRStats := by
  decide +kernel

theorem normChunk_ttir_certified :
    TTIRCertified normChunkTTIR "tt.func public @_ascend_norm_chunk_kernel" normChunkTTIRStats :=
  mkTTIRCertified normChunk_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
