import ChangeRoot
import PivotFixed

/-! Clearing all four coefficient entries over the ring of integers.
Normality lets us use any chosen embedding of the number field. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets NumberField SymStep Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

structure Match (σ : Fontaine.Branch p K) (s : ℂ_[p]) (Q : Quad ℚ[X]) (t : ℕ)
    (A : Quad (𝓞 K)) : Prop where
  pos : 0 < t
  a : σ A.a = (t : ℂ_[p]) * aeval s Q.a
  b : σ A.b = (t : ℂ_[p]) * aeval s Q.b
  c : σ A.c = (t : ℂ_[p]) * aeval s Q.c
  d : σ A.d = (t : ℂ_[p]) * aeval s Q.d


theorem common_nat (B : Finset K) :
    ∃ t : ℕ, 0 < t ∧ ∀ x ∈ B, IsIntegral ℤ ((t : K) * x) := by
  obtain ⟨n,hn,h⟩ := exists_integral_multiples ℤ ℚ B
  refine ⟨n.natAbs,Int.natAbs_pos.mpr hn,?_⟩
  intro x hx
  have hi := h x hx
  rw [zsmul_eq_mul] at hi
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 n with h0|h0
  · rw [abs_of_nonneg h0]
    exact hi
  · rw [abs_of_nonpos h0,Int.cast_neg,neg_mul]
    exact hi.neg

theorem conjugate_preimage [IsGalois ℚ K] (σ τ : Fontaine.Branch p K) (y : K) :
    ∃ x : K, σ x = τ y := by
  let := σ.toAlgebra
  let e : Fontaine.Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  exact ⟨e τ y,RingHom.congr_fun (e.symm_apply_apply τ) y⟩

theorem match_exists (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fontaine.Branch p K) (s : ℂ_[p])
    (hs : ∃ τ : Fontaine.Branch p K, ∃ y : K, τ y = s) (Q : Quad ℚ[X]) :
    ∃ t A, Match σ s Q t A := by
  classical
  obtain ⟨τ,y,rfl⟩ := hs
  obtain ⟨x,hx⟩ := conjugate_preimage σ τ y
  let B : Finset K := {aeval x Q.a, aeval x Q.b, aeval x Q.c, aeval x Q.d}
  obtain ⟨t,ht,h⟩ := common_nat B
  have he (f : ℚ[X]) (hf : aeval x f ∈ B) :
      ∃ z : 𝓞 K, σ z = (t : ℂ_[p]) * aeval (τ y) f := by
    refine ⟨⟨_,h _ hf⟩,?_⟩
    change σ ((t : K) * aeval x f) = _
    rw [map_mul,map_natCast,← RingHom.toRatAlgHom_apply σ (aeval x f),
      ← aeval_algHom_apply,RingHom.toRatAlgHom_apply,hx]
  obtain ⟨a,ha⟩ := he Q.a (by simp [B])
  obtain ⟨b,hb⟩ := he Q.b (by simp [B])
  obtain ⟨c,hc⟩ := he Q.c (by simp [B])
  obtain ⟨d,hd⟩ := he Q.d (by simp [B])
  exact ⟨t,⟨a,b,c,d⟩,ht,ha,hb,hc,hd⟩

end
end Global366.Change
#print axioms Global366.Change.common_nat
#print axioms Global366.Change.conjugate_preimage
#print axioms Global366.Change.match_exists
