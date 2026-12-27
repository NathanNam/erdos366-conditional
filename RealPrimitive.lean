import ChangeCombined

/-! Normalization of the unshifted first row. The binary forms are
ordered by increasing exponent of X. Thus in degree one, the form
aX + bY is row 1 with coefficients b, a in columns 0, 1 respectively. -/
namespace Global366.RealLocal
open SymStep OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]}
  {Q : Fin 8 → Quad ℚ[X]} {d : ℕ}

theorem first_row_orientation {A : Type} [CommRing A] (T : Quad A) :
    powerMatrix 1 T.a T.b T.c T.d 1 1 = T.a ∧
    powerMatrix 1 T.a T.b T.c T.d 1 0 = T.b := by
  norm_num [powerMatrix,entry,Finset.sum_range_succ]

theorem first_row_residue (X : Model F s Q d) (i : Fin 8) :
    F.atShift i.val (powers 1 X.T i 1 1) / F.atShift i.val (X.V i) =
      aeval (s i) (Q i).a ∧
    F.atShift i.val (powers 1 X.T i 1 0) / F.atShift i.val (X.V i) =
      aeval (s i) (Q i).b := by
  have h := X.correct i
  unfold powers
  rw [(first_row_orientation (X.T i)).1,(first_row_orientation (X.T i)).2,
    div_eq_iff h.nonzero,div_eq_iff h.nonzero]
  exact ⟨residue_entry F i.val h.preserves.1 h.cleared.1,
    residue_entry F i.val h.preserves.1 h.cleared.2.1⟩

theorem raw_det (X : Model F s Q d) (i : Fin 8) :
    aeval (s i) (Q i).a * aeval (s i) (Q i).d -
      aeval (s i) (Q i).b * aeval (s i) (Q i).c = 1 := by
  have h := X.correct i
  have hd := h.residue
  obtain ⟨ha,hb,hc,he⟩ := h.cleared
  rw [Quad.det,map_sub,map_mul,map_mul,residue_entry F i.val h.preserves.1 ha,
    residue_entry F i.val h.preserves.1 hb,residue_entry F i.val h.preserves.1 hc,
    residue_entry F i.val h.preserves.1 he] at hd
  apply mul_right_cancel₀ (pow_ne_zero 2 h.nonzero)
  linear_combination hd

/-- The choice depends only on the evaluated first row. Ties favor the X-coordinate. -/
def coordinate (_X : Model F s Q d) (i : Fin 8) : ℂ_[p] :=
  if ‖aeval (s i) (Q i).b‖ ≤ ‖aeval (s i) (Q i).a‖ then
    aeval (s i) (Q i).a else aeval (s i) (Q i).b

theorem coordinate_eq {e : ℕ} (X : Model F s Q d) (Y : Model F s Q e) (i : Fin 8) :
    coordinate X i = coordinate Y i := rfl

theorem coordinate_norm (X : Model F s Q d) (i : Fin 8) :
    ‖coordinate X i‖ = max ‖aeval (s i) (Q i).a‖ ‖aeval (s i) (Q i).b‖ := by
  unfold coordinate
  split
  · exact (max_eq_left ‹_›).symm
  · exact (max_eq_right (le_of_not_ge ‹_›)).symm

theorem coordinate_ne (X : Model F s Q d) (i : Fin 8) : coordinate X i ≠ 0 := by
  intro h
  have he := coordinate_norm X i
  rw [h,norm_zero] at he
  have ha : aeval (s i) (Q i).a = 0 :=
    norm_le_zero_iff.mp ((le_max_left _ _).trans he.ge)
  have hb : aeval (s i) (Q i).b = 0 :=
    norm_le_zero_iff.mp ((le_max_right _ _).trans he.ge)
  have hd := raw_det X i
  rw [ha,hb,zero_mul,zero_mul,sub_zero] at hd
  exact zero_ne_one hd

theorem coordinate_primitive (X : Model F s Q d) (i : Fin 8) :
    max ‖aeval (s i) (Q i).a / coordinate X i‖
      ‖aeval (s i) (Q i).b / coordinate X i‖ = 1 := by
  have hp := norm_pos_iff.mpr (coordinate_ne X i)
  rw [norm_div,norm_div]
  rcases le_total ‖aeval (s i) (Q i).a‖ ‖aeval (s i) (Q i).b‖ with h|h
  · rw [max_eq_right (div_le_div_of_nonneg_right h hp.le),div_eq_iff hp.ne',
      one_mul,coordinate_norm,max_eq_right h]
  · rw [max_eq_left (div_le_div_of_nonneg_right h hp.le),div_eq_iff hp.ne',
      one_mul,coordinate_norm,max_eq_left h]

theorem coordinate_ord (X : Model F s Q d) (i : Fin 8) :
    ord p (coordinate X i) * Real.log p.val =
    -Real.log (max ‖aeval (s i) (Q i).a‖ ‖aeval (s i) (Q i).b‖) := by
  rw [ord_units,coordinate_norm]

end
end Global366.RealLocal
#print axioms Global366.RealLocal.first_row_orientation
#print axioms Global366.RealLocal.first_row_residue
#print axioms Global366.RealLocal.raw_det
#print axioms Global366.RealLocal.coordinate_eq
#print axioms Global366.RealLocal.coordinate_ne
#print axioms Global366.RealLocal.coordinate_norm
#print axioms Global366.RealLocal.coordinate_primitive
#print axioms Global366.RealLocal.coordinate_ord
