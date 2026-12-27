import ChartLift

/-! Rational and p-adic minimal polynomials select the same lift of a
fitted slope. The p-adic algebra structure on the layer need only be
compatible with the residue map. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Lift93 TrivSqZeroExt Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)

/-- A compatible algebra exists, via the constant dual numbers. -/
theorem compatible_padic_algebra :
    ∃ _ : Algebra ℚ_[p.val] (Layer F j), ∀ c : ℚ_[p.val],
      res F j (algebraMap ℚ_[p.val] (Layer F j) c) = algebraMap ℚ_[p.val] ℂ_[p] c :=
  ⟨((const F j).comp (algebraMap ℚ_[p.val] ℂ_[p])).toAlgebra,
    fun c => res_const F j (algebraMap ℚ_[p.val] ℂ_[p] c)⟩

variable [Algebra ℚ_[p.val] (Layer F j)]
variable (hc : ∀ c : ℚ_[p.val], res F j (algebraMap ℚ_[p.val] (Layer F j) c) =
  algebraMap ℚ_[p.val] ℂ_[p] c)

include hc in
theorem padic_lift_iff {s : ℂ_[p]} (hs : IsAlgebraic ℚ s)
    {u : Layer F j} (hr : res F j u = s) :
    aeval u (minpoly ℚ_[p.val] s) = 0 ↔ aeval u (minpoly ℚ s) = 0 := by
  let P := (minpoly ℚ s).map (algebraMap ℚ ℚ_[p.val])
  have hp : aeval s P = 0 := by
    unfold P
    rw [aeval_map_algebraMap,minpoly.aeval]
  obtain ⟨Q,hQ⟩ := minpoly.dvd ℚ_[p.val] s hp
  have hsep : P.Separable := (minpoly.irreducible hs.isIntegral).separable.map
  rw [hQ] at hsep
  have hn : aeval s Q ≠ 0 := by
    have h := (hsep.isCoprime.map (aeval s).toRingHom).ne_zero_or_ne_zero
    exact h.resolve_left (not_not.mpr (minpoly.aeval _ _))
  let ρ : Layer F j →ₐ[ℚ_[p.val]] ℂ_[p] := { res F j with commutes' := hc }
  have he : res F j (aeval u Q) = aeval s Q := by
    change ρ (aeval u Q) = _
    rw [← aeval_algHom_apply,show ρ u = s from hr]
  have hu : IsUnit (aeval u Q) := by
    rw [← isUnit_map_iff (iso F j),isUnit_iff_isUnit_fst,LiftRead93.first,he]
    exact isUnit_iff_ne_zero.mpr hn
  have : IsScalarTower ℚ ℚ_[p.val] (Layer F j) :=
    .of_algebraMap_eq' (Subsingleton.elim _ _)
  have eq : aeval u (minpoly ℚ s) = aeval u P := (aeval_map_algebraMap ℚ_[p.val] u _).symm
  rw [eq,hQ,map_mul,hu.mul_left_eq_zero]

variable {E : Type} [Field E] [NumberField E]
variable {v : PPlace E p.val} {x y : E} {t : Test p}

include hc in
theorem Fits.padic_lift_eq (h : Fits t (atPlace p v x) (atPlace p v y))
    (u : Layer F j) :
    (res F j u = t.s ∧ aeval u (minpoly ℚ_[p.val] t.s) = 0) ↔ u = const F j t.s := by
  constructor
  · rintro ⟨hr,ha⟩
    have hq := (padic_lift_iff F j hc h.algebraic hr).mp ha
    apply (iso F j).injective
    rw [iso_root F j (minpoly.irreducible h.algebraic.isIntegral).separable hq hr,iso_const]
  · rintro rfl
    refine ⟨res_const F j _, (padic_lift_iff F j hc h.algebraic (res_const F j _)).mpr ?_⟩
    rw [← RingHom.toRatAlgHom_apply (const F j),aeval_algHom_apply,minpoly.aeval,map_zero]

include hc in
theorem Fits.unique_padic_layer (h : Fits t (atPlace p v x) (atPlace p v y)) :
    ∃! u : Layer F j, res F j u = t.s ∧ aeval u (minpoly ℚ_[p.val] t.s) = 0 ∧
      ∀ U : F.A, F.atShift j U ≠ 0 → ∀ (Y : Col F) (z : DualNumber ℂ_[p]),
      (Represents F j U t.s Y z ↔ z = iso F j (LiftRead93.reciprocal F j U u Y)) := by
  obtain ⟨u,⟨hr,ha,he⟩,uniq⟩ := h.unique_layer F j
  exact ⟨u,⟨hr,(padic_lift_iff F j hc h.algebraic hr).mpr ha,he⟩,
    fun w hw => uniq w ⟨hw.1,(padic_lift_iff F j hc h.algebraic hw.1).mp hw.2.1,hw.2.2⟩⟩

end
end Global366
#print axioms Global366.compatible_padic_algebra
#print axioms Global366.padic_lift_iff
#print axioms Global366.Fits.padic_lift_eq
#print axioms Global366.Fits.unique_padic_layer
