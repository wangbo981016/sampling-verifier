/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `04_sorted_parts`. -/
def sortedParts : String := include_str "../ptx/04_sorted_parts.ptx"
decode_kernel sortedParts

/-- Sanitized H910C Triton `.ttir` for `04_sorted_parts`. -/
def sortedPartsTTIR : String := include_str "../ttir/04_sorted_parts.ttir"

def sortedPartsTTIRStats : TTIRStats := ⟨13560, 0, 2, 0, 1, 8, 60, 10, 0, 0, 0, 1, 1⟩

theorem sortedParts_certified : Certified sortedParts sortedParts.program :=
  ⟨sortedParts.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem sortedParts_clean :
    sortedParts.program.body.all (isCleanNoAtomOp sortedParts.program.body.length) = true := by
  rw [sortedParts.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem sortedParts_sregs : sortedParts.program.sregs = [.ctaid .x, .ctaid .y, .tid .x] := rfl

theorem sortedParts_has_i64 : sortedParts.program.body.any is64BitAlu = true := by
  rw [sortedParts.body, List.any_map]
  decide +kernel

theorem sortedParts_ttir_stats : scanTTIR sortedPartsTTIR = sortedPartsTTIRStats := by
  decide +kernel

theorem sortedParts_ttir_certified :
    TTIRCertified sortedPartsTTIR "tt.func public @_ascend_sorted_parts_kernel" sortedPartsTTIRStats :=
  mkTTIRCertified sortedParts_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
