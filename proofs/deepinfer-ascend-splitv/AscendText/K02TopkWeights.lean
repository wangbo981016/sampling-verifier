/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `02_topk_weights`. -/
def topkWeights : String := include_str "../ptx/02_topk_weights.ptx"
decode_kernel topkWeights

/-- Sanitized H910C Triton `.ttir` for `02_topk_weights`. -/
def topkWeightsTTIR : String := include_str "../ttir/02_topk_weights.ttir"

def topkWeightsTTIRStats : TTIRStats := ⟨7326, 0, 1, 0, 2, 7, 27, 0, 0, 0, 0, 0, 0⟩

theorem topkWeights_certified : Certified topkWeights topkWeights.program :=
  ⟨topkWeights.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem topkWeights_clean :
    topkWeights.program.body.all (isCleanNoAtomOp topkWeights.program.body.length) = true := by
  rw [topkWeights.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem topkWeights_sregs : topkWeights.program.sregs = [.ctaid .x, .tid .x] := rfl

theorem topkWeights_has_i64 : topkWeights.program.body.any is64BitAlu = true := by
  rw [topkWeights.body, List.any_map]
  decide +kernel

theorem topkWeights_ttir_stats : scanTTIR topkWeightsTTIR = topkWeightsTTIRStats := by
  decide +kernel

theorem topkWeights_ttir_certified :
    TTIRCertified topkWeightsTTIR "tt.func public @_ascend_topk_weights_kernel" topkWeightsTTIRStats :=
  mkTTIRCertified topkWeights_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
