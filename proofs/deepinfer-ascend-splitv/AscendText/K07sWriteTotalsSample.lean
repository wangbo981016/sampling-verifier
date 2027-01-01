/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `07s_write_totals_sample`. -/
def writeTotalsSample : String := include_str "../ptx/07s_write_totals_sample.ptx"
decode_kernel writeTotalsSample

/-- Sanitized H910C Triton `.ttir` for `07s_write_totals_sample`. -/
def writeTotalsSampleTTIR : String := include_str "../ttir/07s_write_totals_sample.ttir"

def writeTotalsSampleTTIRStats : TTIRStats := ⟨46340, 0, 2, 0, 14, 34, 189, 19, 1, 1, 0, 0, 0⟩

theorem writeTotalsSample_certified : Certified writeTotalsSample writeTotalsSample.program :=
  ⟨writeTotalsSample.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem writeTotalsSample_clean :
    writeTotalsSample.program.body.all (isCleanNoAtomOp writeTotalsSample.program.body.length) = true := by
  rw [writeTotalsSample.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem writeTotalsSample_sregs : writeTotalsSample.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem writeTotalsSample_has_i64 : writeTotalsSample.program.body.any is64BitAlu = true := by
  rw [writeTotalsSample.body, List.any_map]
  decide +kernel

theorem writeTotalsSample_ttir_stats : scanTTIR writeTotalsSampleTTIR = writeTotalsSampleTTIRStats := by
  decide +kernel

theorem writeTotalsSample_ttir_certified :
    TTIRCertified writeTotalsSampleTTIR "tt.func public @_ascend_write_totals_chunk_kernel" writeTotalsSampleTTIRStats :=
  mkTTIRCertified writeTotalsSample_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
