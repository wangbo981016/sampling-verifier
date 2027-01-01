/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `09s_draw_sample`. -/
def drawSample : String := include_str "../ptx/09s_draw_sample.ptx"
decode_kernel drawSample

/-- Sanitized H910C Triton `.ttir` for `09s_draw_sample`. -/
def drawSampleTTIR : String := include_str "../ttir/09s_draw_sample.ttir"

def drawSampleTTIRStats : TTIRStats := ⟨54674, 0, 1, 0, 3, 17, 359, 4, 1, 0, 0, 5, 5⟩

theorem drawSample_certified : Certified drawSample drawSample.program :=
  ⟨drawSample.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem drawSample_draw_clean :
    drawSample.program.body.all (isCleanDrawOp drawSample.program.body.length) = true := by
  rw [drawSample.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem drawSample_clean :
    drawSample.program.body.all (isCleanNoAtomOp drawSample.program.body.length) = true :=
  List.all_eq_true.mpr fun op hop =>
    isCleanNoAtomOp_of_draw (List.all_eq_true.mp drawSample_draw_clean op hop)

theorem drawSample_sregs : drawSample.program.sregs = [.ctaid .x, .tid .x] := rfl

theorem drawSample_has_i64 : drawSample.program.body.any is64BitAlu = true := by
  rw [drawSample.body, List.any_map]
  decide +kernel

theorem drawSample_ttir_stats : scanTTIR drawSampleTTIR = drawSampleTTIRStats := by
  decide +kernel

theorem drawSample_ttir_certified :
    TTIRCertified drawSampleTTIR "tt.func public @_ascend_draw_or_verify_kernel" drawSampleTTIRStats :=
  mkTTIRCertified drawSample_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
