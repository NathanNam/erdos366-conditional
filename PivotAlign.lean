import PivotPoint

/-! Integral pivot selection by the larger of the two evaluated norms.
The two changes of basis have determinant one over A itself. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {A : Type} [CommRing A]

theorem integral_row_bound (P : Point p A) (a b x y : A) :
    ‖P.θ (a*x+b*y)‖ ≤ max ‖P.θ a‖ ‖P.θ b‖ := by
  rw [map_add,map_mul,map_mul]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (P.small x)).trans (le_max_left ..)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (P.small y)).trans (le_max_right ..)

private theorem ratio_lift (P : Point p A) (a b : A) (ha : P.θ a ≠ 0)
    (h : ‖P.θ b‖ ≤ ‖P.θ a‖) : ∃ t : A, P.θ a * P.θ t = P.θ b := by
  have hle : ‖P.θ b / P.θ a‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr ha)]
    exact h
  obtain ⟨t,ht⟩ := P.lift _ hle
  exact ⟨t,by rw [ht,mul_div_cancel₀ _ ha]⟩

/-- After clearing the second entry, the determinant is the exact product
of the two diagonal values. No unit correction is needed. -/
theorem align_det (P : Point p A) (a b c d e f g h : A)
    (he : e*h-f*g = 1) (hf : P.θ (a*f+b*h) = 0) :
    P.θ (a*e+b*g) * P.θ (c*f+d*h) = P.θ (a*d-b*c) := by
  have hd : (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by
    ring
  rw [he,mul_one] at hd
  rw [← hd,map_sub,map_mul,map_mul,hf,zero_mul,sub_zero]

theorem align (P : Point p A) (a b c d : A) (hdet : P.θ (a*d-b*c) ≠ 0) :
    ∃ e f g h : A, e*h-f*g = 1 ∧ P.θ (a*f+b*h) = 0 ∧ P.θ (a*e+b*g) ≠ 0 ∧
      (∀ x y : A, ‖P.θ (a*x+b*y)‖ ≤ ‖P.θ (a*e+b*g)‖) ∧ P.θ (c*f+d*h) ≠ 0 := by
  have hrow (ha : P.θ a = 0) (hb : P.θ b = 0) : False := by
    apply hdet
    rw [map_sub,map_mul,map_mul,ha,hb,zero_mul,zero_mul,sub_zero]
  have hs : ∃ e f g h : A, e*h-f*g = 1 ∧ P.θ (a*f+b*h) = 0 ∧
      ‖P.θ (a*e+b*g)‖ = max ‖P.θ a‖ ‖P.θ b‖ := by
    rcases le_total ‖P.θ b‖ ‖P.θ a‖ with h | h
    · have ha : P.θ a ≠ 0 := by
        intro ha
        exact hrow ha (norm_le_zero_iff.mp (by simpa [ha] using h))
      obtain ⟨t,ht⟩ := ratio_lift P a b ha h
      exact ⟨1,-t,0,1,by simp,by simp [ht],by simp [max_eq_left h]⟩
    · have hb : P.θ b ≠ 0 := by
        intro hb
        exact hrow (norm_le_zero_iff.mp (by simpa [hb] using h)) hb
      obtain ⟨t,ht⟩ := ratio_lift P b a hb h
      exact ⟨0,-1,1,t,by simp,by simp [ht],by simp [max_eq_right h]⟩
  obtain ⟨e,f,g,h,he,hf,hmax⟩ := hs
  rw [← align_det P a b c d e f g h he hf] at hdet
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hdet
  exact ⟨e,f,g,h,he,hf,hx,fun x y => (integral_row_bound P a b x y).trans_eq hmax.symm,hy⟩

end
end Global366.SymStep
#print axioms Global366.SymStep.integral_row_bound
#print axioms Global366.SymStep.align_det
#print axioms Global366.SymStep.align
