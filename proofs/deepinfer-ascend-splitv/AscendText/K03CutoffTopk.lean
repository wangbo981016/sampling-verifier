/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `03_cutoff_topk`. -/
def cutoffTopk : String := include_str "../ptx/03_cutoff_topk.ptx"
decode_kernel cutoffTopk

/-- Sanitized H910C Triton `.ttir` for `03_cutoff_topk`. -/
def cutoffTopkTTIR : String := include_str "../ttir/03_cutoff_topk.ttir"

def cutoffTopkTTIRStats : TTIRStats := ⟨26876, 0, 1, 0, 20, 17, 52, 9, 0, 0, 0, 6, 0⟩

theorem cutoffTopk_certified : Certified cutoffTopk cutoffTopk.program :=
  ⟨cutoffTopk.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem cutoffTopk_clean :
    cutoffTopk.program.body.all (isCleanNoAtomOp cutoffTopk.program.body.length) = true := by
  rw [cutoffTopk.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem cutoffTopk_sregs : cutoffTopk.program.sregs = [.ctaid .x, .tid .x] := rfl

theorem cutoffTopk_has_i64 : cutoffTopk.program.body.any is64BitAlu = true := by
  rw [cutoffTopk.body, List.any_map]
  decide +kernel

theorem cutoffTopk_ttir_stats : scanTTIR cutoffTopkTTIR = cutoffTopkTTIRStats := by
  decide +kernel

theorem cutoffTopk_ttir_certified :
    TTIRCertified cutoffTopkTTIR "tt.func public @_ascend_cutoff_topk_kernel" cutoffTopkTTIRStats :=
  mkTTIRCertified cutoffTopk_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
