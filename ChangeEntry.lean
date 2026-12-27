import ChangeRoot
import ChangeSeparable
import ChangeMonomials

/-! Transfer a polynomial in the lifted generator to the actual
constant from the integral basis ring in the target branch. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open NumberField Lift93 SlotLift Polynomial
variable (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
variable (σ : Fin e ≃ Fontaine.Branch p K)

theorem number_entry (j d : ℕ) (g : Fin e) {s : ℂ_[p]} {x : B F}
    (h : Preserves F j s d x) (f : ℚ[X]) {b v : F.A}
    (hv : F.atShift j v ≠ 0) (hb : incl F b = aeval x f * incl F v)
    (a : 𝓞 K) (t : ℕ) (ha : σ g a = (t:ℂ_[p]) * aeval s f) :
    ((numberFrame F K σ).branch j g).ξ^d ∣
      (actual F K).of a * (numberFrame F K σ).up v -
      (numberFrame F K σ).up b * t := by
  let H := numberFrame F K σ
  let R := H.branch j g
  obtain ⟨G,hG,hd⟩ := number_root F K a (σ g)
  have hy : R.θ ((actual F K).of a) = σ g a := (actual F K).ev_of (j,σ g) a
  have hz : eval₂ (Int.castRingHom ℂ_[p]) (R.θ ((actual F K).of a)) G = 0 := by
    have he := congrArg R.θ hG
    simp only [eval₂_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,Int.coe_castRingHom,
      map_intCast,map_zero] at he ⊢
    exact he
  let f' := (t:ℚ[X])*f
  have hv' : aeval s f' = R.θ ((actual F K).of a) := by
    rw [hy,ha]
    simp [f']
  have hb' : incl F (b*t) = aeval x f' * incl F v := by
    rw [map_mul,hb,map_natCast]
    unfold f'
    rw [map_mul,map_natCast]
    ring
  rw [← hv'] at hz
  have he := preserved_branch F j R H.up (H.restrict j g) h f' G hz hv hb'
    (y := (actual F K).of a) (by rw [hG]; exact dvd_zero _) hv' (by rw [hy]; exact hd)
  rw [map_mul,map_natCast] at he
  exact he

end
end Global366.Change

#print axioms Global366.Change.number_entry
