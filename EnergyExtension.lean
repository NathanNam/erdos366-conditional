import EnergyCompare
/-! Uniform restriction of embeddings along the field extension in the
packet construction. Apply this both over the complex numbers and
over the completed algebraic closures at finite primes. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Algebra K E] [IsScalarTower ℚ K E]
  {x y : K} {T : Family K}

abbrev incl (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsScalarTower ℚ K E] := IsScalarTower.toAlgHom ℚ K E

section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]

def towerLabels (τ : K →ₐ[ℚ] Ω) : Aut K ≃ (K →ₐ[ℚ] Ω) :=
  Equiv.ofBijective (fun g => τ.comp g.toAlgHom) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,?_⟩
    · intro g h he
      ext a
      exact τ.injective (DFunLike.congr_fun he a)
    · rw [AlgHom.card,← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ K)

variable (E)
theorem restrict_average (f : (K →ₐ[ℚ] Ω) → ℝ) :
    (∑ σ : E →ₐ[ℚ] Ω, f (σ.comp (incl K E))) / (Module.finrank ℚ E:ℝ) =
      (∑ τ : K →ₐ[ℚ] Ω, f τ) / (Module.finrank ℚ K:ℝ) := by
  have h (g : Aut K) :
      (∑ σ : E →ₐ[ℚ] Ω, f ((σ.comp (incl K E)).comp g.toAlgHom)) =
        ∑ σ : E →ₐ[ℚ] Ω, f (σ.comp (incl K E)) := by
    let a := g.liftNormal E
    let e : (E →ₐ[ℚ] Ω) ≃ (E →ₐ[ℚ] Ω) :=
      { toFun := fun τ => τ.comp a.toAlgHom
        invFun := fun τ => τ.comp a.symm.toAlgHom
        left_inv := fun τ => by ext z; simp
        right_inv := fun τ => by ext z; simp }
    refine Eq.trans ?_ (Equiv.sum_comp e (fun τ => f (τ.comp (incl K E))))
    apply sum_congr rfl
    intro σ _
    apply congrArg f
    ext x
    change σ (algebraMap K E (g x)) = σ (g.liftNormal E (algebraMap K E x))
    rw [AlgEquiv.liftNormal_commutes]
  have he := congrArg (fun w : Aut K → ℝ => ∑ g, w g) (funext h)
  rw [sum_comm] at he
  have hr (σ : E →ₐ[ℚ] Ω) :
      (∑ g : Aut K, f ((σ.comp (incl K E)).comp g.toAlgHom)) = ∑ τ, f τ :=
    Equiv.sum_comp (towerLabels (σ.comp (incl K E))) f
  simp_rw [hr] at he
  rw [sum_const,sum_const,card_univ,card_univ,AlgHom.card,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,nsmul_eq_mul,nsmul_eq_mul] at he
  rw [div_eq_div_iff (by exact_mod_cast Module.finrank_pos.ne')
    (by exact_mod_cast Module.finrank_pos.ne'),mul_comm,← he,mul_comm]

end

variable (K E)
def below (p : Nat.Primes) (w : PPlace E p.val) : PPlace K p.val :=
  placeOf p ((atPlace p w).comp (incl K E))

omit [IsGalois ℚ K] [IsGalois ℚ E] in
theorem below_abv (p : Nat.Primes) (w : PPlace E p.val) (a : K) :
    (below K E p w).val.abv a = w.val.abv (incl K E a) :=
  (norm_placeOf p ((atPlace p w).comp (incl K E)) a).symm.trans (norm_atPlace p w _)

theorem weights (p : Nat.Primes) (f : PPlace K p.val → ℝ) :
    (∑ w : PPlace E p.val, w.place.weight * f (below K E p w)) =
      ∑ v : PPlace K p.val, v.place.weight * f v := by
  have hh (σ : E →ₐ[ℚ] ℂ_[p]) :
      below K E p (placeOf p σ) = placeOf p (σ.comp (incl K E)) := by
    apply (placeOf_eq_iff p _ _).mpr
    intro a
    exact (norm_atPlace p _ (incl K E a)).trans (norm_placeOf p σ _).symm
  rw [← average_by_place p (fun w => f (below K E p w)),← average_by_place p f,
    AlgHom.card,AlgHom.card]
  simp_rw [hh]
  exact restrict_average E (fun τ => f (placeOf p τ))

variable {K E}
theorem arch_lift (x y : K) :
    archMean (incl K E x) (incl K E y) = archMean x y :=
  restrict_average E (archLog x y)

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.restrict_average
#print axioms Global366.SlotEnergy.weights
#print axioms Global366.SlotEnergy.arch_lift
