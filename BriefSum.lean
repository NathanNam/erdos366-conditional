import BriefArch
import BriefTable

namespace Global366.Fixed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem arch_test : (archU low high).1 ≤ (archU low high).2 + 207588 * 10^16 := by
  decide +kernel

theorem arch_limit : Z ≤ 20.7588 := by
  have h : ((archU low high).1 : ℝ) ≤ ((archU low high).2 : ℝ) + 207588 * 10^16 := by
    exact_mod_cast arch_test
  apply le_trans (Z_le checked)
  rw [read]
  linarith only [h]

end Global366.Fixed
#print axioms Global366.Fixed.arch_test
#print axioms Global366.Fixed.arch_limit
