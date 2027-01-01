/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `09v_draw_verify`. -/
def drawVerify : String := include_str "../ptx/09v_draw_verify.ptx"
decode_kernel drawVerify

/-- Sanitized H910C Triton `.ttir` for `09v_draw_verify`. -/
def drawVerifyTTIR : String := include_str "../ttir/09v_draw_verify.ttir"

def drawVerifyTTIRStats : TTIRStats := ⟨144694, 0, 1, 0, 18, 74, 875, 4, 5, 0, 0, 5, 6⟩

theorem drawVerify_certified : Certified drawVerify drawVerify.program :=
  ⟨drawVerify.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem drawVerify_draw_clean :
    drawVerify.program.body.all (isCleanDrawOp drawVerify.program.body.length) = true := by
  rw [drawVerify.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem drawVerify_clean :
    drawVerify.program.body.all (isCleanNoAtomOp drawVerify.program.body.length) = true :=
  List.all_eq_true.mpr fun op hop =>
    isCleanNoAtomOp_of_draw (List.all_eq_true.mp drawVerify_draw_clean op hop)

theorem drawVerify_sregs : drawVerify.program.sregs = [.ctaid .x, .tid .x] := rfl

theorem drawVerify_has_i64 : drawVerify.program.body.any is64BitAlu = true := by
  rw [drawVerify.body, List.any_map]
  decide +kernel

theorem drawVerify_ttir_stats : scanTTIR drawVerifyTTIR = drawVerifyTTIRStats := by
  decide +kernel

theorem drawVerify_ttir_certified :
    TTIRCertified drawVerifyTTIR "tt.func public @_ascend_draw_or_verify_kernel" drawVerifyTTIRStats :=
  mkTTIRCertified drawVerify_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
