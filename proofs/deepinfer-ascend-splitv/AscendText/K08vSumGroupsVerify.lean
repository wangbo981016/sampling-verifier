/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `08v_sum_groups_verify`. -/
def sumGroupsVerify : String := include_str "../ptx/08v_sum_groups_verify.ptx"
decode_kernel sumGroupsVerify

/-- Sanitized H910C Triton `.ttir` for `08v_sum_groups_verify`. -/
def sumGroupsVerifyTTIR : String := include_str "../ttir/08v_sum_groups_verify.ttir"

def sumGroupsVerifyTTIRStats : TTIRStats := ⟨17818, 0, 2, 0, 3, 42, 185, 0, 0, 0, 1, 0, 0⟩

theorem sumGroupsVerify_certified : Certified sumGroupsVerify sumGroupsVerify.program :=
  ⟨sumGroupsVerify.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem sumGroupsVerify_draw_clean :
    sumGroupsVerify.program.body.all (isCleanDrawOp sumGroupsVerify.program.body.length) = true := by
  rw [sumGroupsVerify.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem sumGroupsVerify_clean :
    sumGroupsVerify.program.body.all (isCleanNoAtomOp sumGroupsVerify.program.body.length) = true :=
  List.all_eq_true.mpr fun op hop =>
    isCleanNoAtomOp_of_draw (List.all_eq_true.mp sumGroupsVerify_draw_clean op hop)

theorem sumGroupsVerify_sregs : sumGroupsVerify.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem sumGroupsVerify_has_i64 : sumGroupsVerify.program.body.any is64BitAlu = true := by
  rw [sumGroupsVerify.body, List.any_map]
  decide +kernel

theorem sumGroupsVerify_ttir_stats : scanTTIR sumGroupsVerifyTTIR = sumGroupsVerifyTTIRStats := by
  decide +kernel

theorem sumGroupsVerify_ttir_certified :
    TTIRCertified sumGroupsVerifyTTIR "tt.func public @_ascend_sum_groups_kernel" sumGroupsVerifyTTIRStats :=
  mkTTIRCertified sumGroupsVerify_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
