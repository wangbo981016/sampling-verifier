/-
Copyright (c) 2026 TokenSpeed Authors. All rights reserved.
Licensed under the MIT License.
-/
import AscendText.Kit

namespace AscendSplitV

set_option maxHeartbeats 120000000
set_option maxRecDepth 600000

/-- Sanitized H910C Triton `.ttir` for `05_cutoff_full`. -/
def cutoffFullTTIR : String := include_str "../ttir/05_cutoff_full.ttir"

def cutoffFullTTIRStats : TTIRStats := ⟨132106, 0, 1, 0, 12, 98, 383, 22, 0, 0, 0, 1, 4⟩

theorem cutoffFull_ttir_stats : scanTTIR cutoffFullTTIR = cutoffFullTTIRStats := by
  decide +kernel

theorem cutoffFull_ttir_certified :
    TTIRCertified cutoffFullTTIR "tt.func public @_ascend_cutoff_full_kernel" cutoffFullTTIRStats :=
  mkTTIRCertified cutoffFull_ttir_stats rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)

end AscendSplitV
