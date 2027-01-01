/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV
open Lachesis Lachesis.Front

set_option maxHeartbeats 80000000
set_option maxRecDepth 500000

/-- Sanitized B300 Triton PTX (`enable_fp_fusion=False, num_warps=1`) for `01_norm_reduce`. -/
def normReduce : String := include_str "../ptx/01_norm_reduce.ptx"
decode_kernel normReduce

/-- Sanitized H910C Triton `.ttir` for `01_norm_reduce`. -/
def normReduceTTIR : String := include_str "../ttir/01_norm_reduce.ttir"

def normReduceTTIRStats : TTIRStats := ⟨18236, 0, 1, 0, 12, 33, 29, 6, 0, 0, 0, 0, 0⟩

theorem normReduce_certified : Certified normReduce normReduce.program :=
  ⟨normReduce.decoded, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

theorem normReduce_clean :
    normReduce.program.body.all (isCleanNoAtomOp normReduce.program.body.length) = true := by
  rw [normReduce.body, List.length_map, List.length_range, List.all_map]
  decide +kernel

theorem normReduce_sregs : normReduce.program.sregs = [.ctaid .x, .tid .x] := rfl

theorem normReduce_has_i64 : normReduce.program.body.any is64BitAlu = true := by
  rw [normReduce.body, List.any_map]
  decide +kernel

theorem normReduce_ttir_stats : scanTTIR normReduceTTIR = normReduceTTIRStats := by
  decide +kernel

theorem normReduce_ttir_certified :
    TTIRCertified normReduceTTIR "tt.func public @_ascend_norm_reduce_kernel" normReduceTTIRStats :=
  mkTTIRCertified normReduce_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
