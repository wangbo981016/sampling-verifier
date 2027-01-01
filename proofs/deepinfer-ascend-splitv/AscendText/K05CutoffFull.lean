/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 600000000
set_option maxRecDepth 800000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `05_cutoff_full`. -/
def cutoffFull : String := include_str "../ptx/05_cutoff_full.ptx"
decode_kernel cutoffFull

theorem cutoffFull_certified : Certified cutoffFull cutoffFull.program :=
  ⟨cutoffFull.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem cutoffFull_clean :
    cutoffFull.program.body.all (isCleanNoAtomOp cutoffFull.program.body.length) = true := by
  rw [cutoffFull.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem cutoffFull_sregs : cutoffFull.program.sregs = [.ctaid .x, .tid .x] := rfl

theorem cutoffFull_has_i64 : cutoffFull.program.body.any is64BitAlu = true := by
  rw [cutoffFull.body, List.any_map]
  decide +kernel

end AscendSplitV
