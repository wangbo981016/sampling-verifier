/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `07v_write_totals_verify`. -/
def writeTotalsVerify : String := include_str "../ptx/07v_write_totals_verify.ptx"
decode_kernel writeTotalsVerify

/-- Sanitized H910C Triton `.ttir` for `07v_write_totals_verify`. -/
def writeTotalsVerifyTTIR : String := include_str "../ttir/07v_write_totals_verify.ttir"

def writeTotalsVerifyTTIRStats : TTIRStats := ⟨50030, 0, 2, 0, 16, 36, 200, 20, 1, 1, 0, 0, 0⟩

theorem writeTotalsVerify_certified : Certified writeTotalsVerify writeTotalsVerify.program :=
  ⟨writeTotalsVerify.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem writeTotalsVerify_clean :
    writeTotalsVerify.program.body.all (isCleanNoAtomOp writeTotalsVerify.program.body.length) = true := by
  rw [writeTotalsVerify.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem writeTotalsVerify_sregs : writeTotalsVerify.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem writeTotalsVerify_has_i64 : writeTotalsVerify.program.body.any is64BitAlu = true := by
  rw [writeTotalsVerify.body, List.any_map]
  decide +kernel

theorem writeTotalsVerify_ttir_stats : scanTTIR writeTotalsVerifyTTIR = writeTotalsVerifyTTIRStats := by
  decide +kernel

theorem writeTotalsVerify_ttir_certified :
    TTIRCertified writeTotalsVerifyTTIR "tt.func public @_ascend_write_totals_chunk_kernel" writeTotalsVerifyTTIRStats :=
  mkTTIRCertified writeTotalsVerify_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
