import Finish93

/-! A necessary bound for the part of the size-limited scan beyond
the weighted cutoff. No squarefreeness or adjacency is assumed. -/
namespace Weighted93
set_option autoImplicit false
variable {x y z : ℕ}

theorem scanBox (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (ha : x^3*y^4*z^5 ≤ 2^60) (hw : 2^186 < x^6*y^11*z^16) :
    x ≤ 3 ∧ y ≤ 10 ∧ z ≤ 4096 ∧ x^2*y ≤ 10 := by
  have hid : (x^6*y^11*z^16)^5 * (x^2*y)^9 = (x^3*y^4*z^5)^16 := by ring
  have hxy : x^2*y ≤ 10 := by
    by_contra! h
    have e := Nat.mul_le_mul (Nat.pow_le_pow_left hw.le 5)
      (Nat.pow_le_pow_left (by omega : 11 ≤ x^2*y) 9)
    rw [hid] at e
    exact (by decide +kernel : (2^60:ℕ)^16 < (2^186)^5 * 11^9).not_ge
      (e.trans (Nat.pow_le_pow_left ha 16))
  have hx' : x ≤ 3 := by
    by_contra! h
    have e := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 4 ≤ x) 2)
      (by omega : 1 ≤ y)
    exact (by decide : ¬ (4:ℕ)^2*1 ≤ 10) (e.trans hxy)
  have hy' : y ≤ 10 := by
    simpa using (Nat.mul_le_mul_right y (show 1 ≤ x^2 from Nat.one_le_pow _ _ hx)).trans hxy
  have hz' : z ≤ 4096 := by
    by_contra! h
    have t : 1 ≤ x^3*y^4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e := Nat.mul_le_mul t (Nat.pow_le_pow_left (by omega : 4097 ≤ z) 5)
    exact (by decide +kernel : ¬ 1*(4097:ℕ)^5 ≤ 2^60) (e.trans ha)
  exact ⟨hx',hy',hz',hxy⟩

theorem scanBoxCases (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : x^3*y^4*z^5 ≤ 2^60) (hw : 2^186 < x^6*y^11*z^16) :
    (x=1 ∧ y≤10) ∨ (x=2 ∧ y≤2) ∨ (x=3 ∧ y=1) := by
  obtain ⟨h₁,h₂,_,h₃⟩ := scanBox hx hy hz ha hw
  interval_cases x <;> norm_num at h₃ ⊢ <;> omega

end Weighted93
#print axioms Weighted93.scanBox
#print axioms Weighted93.scanBoxCases
