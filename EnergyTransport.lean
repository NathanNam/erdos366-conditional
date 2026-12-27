import EnergyExtension

/-! Change of field. The only local assumption is stated for two
embeddings inducing the same absolute value, with no global estimate. -/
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

def LocalTransport : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (p : Nat.Primes)
    (σ τ : F →ₐ[ℚ] ℂ_[p]), (∀ a, ‖σ a‖ = ‖τ a‖) →
    ∀ x y : F, Nonrational x y → ∀ t : Test p, Fits t (σ x) (σ y) →
      ∃ s : Test p, Fits s (τ x) (τ y) ∧ s.f = t.f ∧ s.w = t.w ∧ D s = D t

variable (E)
theorem height_lift (x y : K) (p : Nat.Primes) :
    heightAt (incl K E x) (incl K E y) p = heightAt x y p := by
  unfold heightAt
  rw [← weights K E p (fun v => logSize p v x y)]
  simp only [logSize,below_abv]

theorem allowance_lift (x y : K) :
    GainLink.allowance (incl K E x) (incl K E y) = GainLink.allowance x y := by
  simp only [GainLink.allowance,projective,arch_lift,height_lift]

omit [IsGalois ℚ K] [IsGalois ℚ E] in
theorem nonrational_lift (h : Nonrational x y) :
    Nonrational (incl K E x) (incl K E y) := by
  refine ⟨(map_ne_zero_iff _ (incl K E).injective).mpr h.1,?_⟩
  intro r he
  apply h.2 r
  apply (incl K E).injective
  rw [map_mul,map_ratCast]
  exact he

theorem family_lift (hl : LocalTransport) (h : Nonrational x y)
    (ht : Wdata x y T) (hs : Stable x y T) :
    ∃ U : Family E, Wdata (incl K E x) (incl K E y) U ∧
      Stable (incl K E x) (incl K E y) U ∧ GainLink.charge U = GainLink.charge T := by
  have haux (p : Nat.Primes) (w : PPlace E p.val) :=
    hl K p (atPlace p (below K E p w)) ((atPlace p w).comp (incl K E))
      (fun a => (norm_atPlace p _ a).trans
        ((below_abv K E p w a).trans (norm_atPlace p w _).symm)) x y h _ (ht.1 p _)
  choose U hU hf hw hd using haux
  have hu : Wdata (incl K E x) (incl K E y) U := by
    obtain ⟨S,hS⟩ := ht.2
    exact ⟨hU,S,fun p hp w => (hw p w).trans (hS p hp _)⟩
  refine ⟨U,hu,?_,?_⟩
  · rw [stable_iff (nonrational_lift E h) hu]
    intro a
    have he (p : Nat.Primes) : excessAt a U p = excessAt a T p := by
      unfold excessAt
      rw [← weights K E p (fun v => signedWeight a (T p v))]
      simp only [signedWeight,hf,hw]
    simpa only [excessMass,he] using (stable_iff h ht).mp hs a
  · have hg (p : Nat.Primes) : sourceGain U p = sourceGain T p := by
      unfold sourceGain
      rw [← weights K E p (fun v => D (T p v) * Real.log p.val - Cprime p/2)]
      simp only [hd]
    have hc (p : Nat.Primes) : sourceCost U p = sourceCost T p := by
      unfold sourceCost
      rw [← weights K E p (fun v => (T p v).w * Real.log p.val *
        max (flagHeight (T p v).f) (-Bsource/2))]
      simp only [hf,hw]
    simp only [GainLink.charge,hg,hc]

end
end Global366.SlotEnergy
#print Global366.SlotEnergy.LocalTransport
#print axioms Global366.SlotEnergy.allowance_lift
#print axioms Global366.SlotEnergy.nonrational_lift
#print axioms Global366.SlotEnergy.family_lift
