/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `08s_sum_groups_sample`. -/
def sumGroupsSample : String := include_str "../ptx/08s_sum_groups_sample.ptx"
decode_kernel sumGroupsSample

/-- Sanitized H910C Triton `.ttir` for `08s_sum_groups_sample`. -/
def sumGroupsSampleTTIR : String := include_str "../ttir/08s_sum_groups_sample.ttir"

def sumGroupsSampleTTIRStats : TTIRStats := ⟨10351, 0, 2, 0, 1, 20, 140, 0, 0, 0, 1, 0, 0⟩

theorem sumGroupsSample_certified : Certified sumGroupsSample sumGroupsSample.program :=
  ⟨sumGroupsSample.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem sumGroupsSample_draw_clean :
    sumGroupsSample.program.body.all (isCleanDrawOp sumGroupsSample.program.body.length) = true := by
  rw [sumGroupsSample.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem sumGroupsSample_clean :
    sumGroupsSample.program.body.all (isCleanNoAtomOp sumGroupsSample.program.body.length) = true :=
  List.all_eq_true.mpr fun op hop =>
    isCleanNoAtomOp_of_draw (List.all_eq_true.mp sumGroupsSample_draw_clean op hop)

theorem sumGroupsSample_sregs : sumGroupsSample.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem sumGroupsSample_has_i64 : sumGroupsSample.program.body.any is64BitAlu = true := by
  rw [sumGroupsSample.body, List.any_map]
  decide +kernel

theorem sumGroupsSample_ttir_stats : scanTTIR sumGroupsSampleTTIR = sumGroupsSampleTTIRStats := by
  decide +kernel

theorem sumGroupsSample_ttir_certified :
    TTIRCertified sumGroupsSampleTTIR "tt.func public @_ascend_sum_groups_kernel" sumGroupsSampleTTIRStats :=
  mkTTIRCertified sumGroupsSample_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
