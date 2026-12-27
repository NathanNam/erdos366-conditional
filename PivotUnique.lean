import PivotHensel

/-! Uniqueness of finite-order lifts in the p-inverted ring and
compatibility under reduction. Equality of residues suffices. -/
namespace Global366.SlotLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt Polynomial Lift93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)

/-- A nonzero residue allows cancellation at every finite order. -/
theorem cancel_unit (d : ℕ) {t z : B F} (ht : fst (loc F j t) ≠ 0)
    (h : incl F (F.ξ j)^d ∣ t*z) : incl F (F.ξ j)^d ∣ z := by
  have hu : IsUnit (loc F j t) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr ht)
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  obtain ⟨w,hw⟩ := loc_surj F j u
  have he : incl F (F.ξ j) ∣ 1-t*w := by
    apply dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
    rw [←loc_zero,map_sub,map_one,map_mul,hw,hu,sub_self]
  induction d with
  | zero => simp
  | succ k ih =>
    have hk := ih ((pow_dvd_pow _ (Nat.le_succ k)).trans h)
    have hh : incl F (F.ξ j)^(k+1) ∣ z*(1-t*w) := by
      rw [pow_succ]
      exact mul_dvd_mul hk he
    exact (show z = (t*z)*w + z*(1-t*w) by ring).symm ▸
      dvd_add (dvd_mul_of_dvd_left h w) hh

theorem unique_residue {Q : ℚ[X]} (hq : Q.Separable) {s : ℂ_[p]} (hs : aeval s Q = 0)
    (d : ℕ) {x y : B F} (hx : fst (loc F j x) = s) (hy : fst (loc F j y) = s)
    (hxQ : incl F (F.ξ j)^d ∣ aeval x Q) (hyQ : incl F (F.ξ j)^d ∣ aeval y Q) :
    incl F (F.ξ j)^d ∣ x-y := by
  let φ : B F →+* ℂ_[p] := (fstHom ℚ ℂ_[p] ℂ_[p]).toRingHom.comp (loc F j)
  have hv : fst (loc F j (aeval y Q.derivative)) = aeval s Q.derivative := by
    change φ (aeval y Q.derivative) = _
    rw [← RingHom.toRatAlgHom_apply φ,← aeval_algHom_apply,RingHom.toRatAlgHom_apply]
    rw [show φ y = s from hy]
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (Q.map (algebraMap ℚ (B F))) y (x-y)
  simp only [derivative_map,eval_map_algebraMap,add_sub_cancel] at hc
  apply cancel_unit F j d (t := c*(x-y)+aeval y Q.derivative)
  · rw [map_add,map_mul,map_sub,fst_add,fst_mul,fst_sub,hx,hy,sub_self,mul_zero,zero_add,hv]
    exact hq.aeval_derivative_ne_zero hs
  · rw [add_mul,mul_assoc,←sq]
    exact (show c*(x-y)^2 + aeval y Q.derivative*(x-y) = aeval x Q - aeval y Q from
      eq_sub_of_add_eq hc).symm ▸ dvd_sub hxQ hyQ

theorem hensel_unique {Q : ℚ[X]} (hq : Q.Separable) {s : ℂ_[p]} (hs : aeval s Q = 0)
    (d : ℕ) {x y : B F} (hx : loc F j x = inl s) (hy : loc F j y = inl s)
    (hxQ : incl F (F.ξ j)^d ∣ aeval x Q) (hyQ : incl F (F.ξ j)^d ∣ aeval y Q) :
    incl F (F.ξ j)^d ∣ x-y :=
  unique_residue F j hq hs d (by rw [hx,fst_inl]) (by rw [hy,fst_inl]) hxQ hyQ

/-- All higher-precision choices reduce to the same lower-precision class. -/
theorem hensel_compatible {Q : ℚ[X]} (hq : Q.Separable) {s : ℂ_[p]} (hs : aeval s Q = 0)
    {d e : ℕ} (hle : d ≤ e) {x y : B F} (hx : loc F j x = inl s) (hy : loc F j y = inl s)
    (hxQ : incl F (F.ξ j)^d ∣ aeval x Q) (hyQ : incl F (F.ξ j)^e ∣ aeval y Q) :
    Ideal.Quotient.mk (Ideal.span {incl F (F.ξ j)^d}) x =
      Ideal.Quotient.mk (Ideal.span {incl F (F.ξ j)^d}) y := by
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  exact hensel_unique F j hq hs d hx hy hxQ ((pow_dvd_pow _ hle).trans hyQ)

/-- A compatible system at all finite precisions. No completeness of
the localized ring is assumed, and no limit in it is asserted. -/
theorem hensel_system {Q : ℚ[X]} (hq : Q.Separable) {s : ℂ_[p]} (hs : aeval s Q = 0) :
    ∃ x : ℕ → B F,
      (∀ d, loc F j (x d) = inl s ∧ incl F (F.ξ j)^d ∣ aeval (x d) Q) ∧
      ∀ d e, d ≤ e → incl F (F.ξ j)^d ∣ x d - x e := by
  choose x hx using hensel F j hq hs
  refine ⟨x,hx,fun d e hle => ?_⟩
  exact hensel_unique F j hq hs d (hx d).1 (hx e).1 (hx d).2
    ((pow_dvd_pow _ hle).trans (hx e).2)

end
end Global366.SlotLift
#print axioms Global366.SlotLift.cancel_unit
#print axioms Global366.SlotLift.unique_residue
#print axioms Global366.SlotLift.hensel_unique
#print axioms Global366.SlotLift.hensel_compatible
#print axioms Global366.SlotLift.hensel_system
