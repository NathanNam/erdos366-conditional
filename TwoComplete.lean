import BinaryPrice

/-! Verification of the entire local hypothesis at two. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93 Profile366 Finset

theorem reflected {T : Fin 4 → ℂ_[p]} {X : ℂ_[p]}
    (hT : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i)) (z : ℂ_[p]) :
    z^4-8*(-X)*z^3+18*z^2-27=∏ i, (z-(-T i)) := by
  have h := hT (-z)
  rw [show (∏ i, (-z-T i)) = ∏ i, (-1)*(z-(-T i)) by
    exact prod_congr rfl (fun i _ => by ring),Finset.prod_mul_distrib] at h
  norm_num at h
  simp only [sub_neg_eq_add]
  linear_combination h

theorem sumAtSign {T : Fin 4 → ℂ_[p]} {X ε : ℂ_[p]} {m : ℕ}
    (hp : p.val=2) (he : ε^2=1) (hx : VExact p.val (X+ε) (m-1:ℝ))
    (hT : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i))
    (v : Fin 4 → ℝ) (hv : ∀ i, VExact p.val (T i-ε) (v i)) :
    ∑ i, v i = (m:ℝ)+2 := by
  have h := exactProd (fun i => (hv i).neg) Finset.univ
  simp only [neg_sub] at h
  rw [← hT,← Jet93.factorization ε X ε he,sub_self,zero_mul,zero_sub] at h
  have h1 := h.unique (((Binary.eight hp).mul hx).mul ((unitSign he).pow 3)).neg
  linarith

theorem positiveTwo : PositiveTwo := by
  intro p hp a m hm ha w z F ζ hz
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ_[p])+1) (show 0<2 by decide)
  obtain ⟨ε,he,hx,_⟩ := Binary.chooseEven hp (by exact_mod_cast hm) ha hX
  obtain ⟨T,hT⟩ := splitQuartic X
  have hS := reflected hT
  obtain ⟨U,V,hU,hV,hz'⟩ := cubes _ X T (fun i => -T i) hX hT hS
  have ht (i : Fin 4) : (T i)^4-8*X*(T i)^3+18*(T i)^2-27=0 := by
    rw [hT]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have ht' (i : Fin 4) : (-T i)^4-8*(-X)*(-T i)^3+18*(-T i)^2-27=0 := by
    rw [hS]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have h₁ (i : Fin 4) (k : Fin 3) := Binary.evenAFamily F hp hm ha hX he hx hz (ht i) (hU i k)
  have hx' : VExact p.val (-X+(-ε)) (m-1:ℝ) := by rw [← neg_add]; exact hx.neg
  have hX' : (-X)^2=(a:ℂ_[p])+1 := by rw [neg_sq,hX]
  have he' : (-ε)^2=1 := by rw [neg_sq,he]
  have h₂ (i : Fin 4) (k : Fin 3) := Binary.evenAFamily F hp hm ha hX' he' hx' hz (ht' i) (hV i k)
  choose v d hv hc cs using fun i => h₁ i 0
  have hs := sumAtSign hp he hx hT v hv
  refine ⟨U,V,fun i _ => binPart ε m (v i) w z,fun i _ => binPart (-ε) m (v i) w z,hz',?_,?_,?_⟩
  · intro i k
    dsimp only
    obtain ⟨b,t,hb,ch,hc'⟩ := h₁ i k
    rw [(hv i).unique hb]
    exact fromBinary F hp hc' ch w z
  · intro i k
    dsimp only
    obtain ⟨b,t,hb,ch,hc'⟩ := h₂ i k
    rw [show -T i- -ε = -(T i-ε) by ring] at hb
    rw [(hv i).neg.unique hb]
    exact fromBinary F hp hc' ch w z
  · exact (binSum he hm v hs (fun i => ⟨d i,cs i⟩) w z).symm.le

theorem atTwoComplete : AtTwo := reduceTwo positiveTwo

end
end Read366
#print axioms Read366.sumAtSign
#print axioms Read366.positiveTwo
#print axioms Read366.atTwoComplete
