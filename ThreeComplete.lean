import ThreePrices
import ThreePair
import TernaryFlag93

/-! The unit root at three and completion of all regular ternary cases. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93 Profile366 Finset Pivot93
variable {ζ X ε t U : ℂ_[p]} {m : ℝ} {a : ℤ}
open scoped Classical in
def threePart (ε : ℂ_[p]) (m : ℝ) (w : Pair) :=
  if ε=1 then 1 + integrated (m-3/2) (m-5/2) |w.1| (4/3)
  else integrated (m-1/2) (m-3/2) |w.2| 12

theorem threeClose (hp : p.val=3) (hz : ζ^2+ζ+1=0) (hm : 3≤m)
    (he : ε^2=1) (h : VExact p.val (t-ε) m)
    (hd : VBound p.val (F.D (t-ε)) (m-1)) (hu : U^3=t) (w : Pair) :
    Row F ζ U (threePart ε m w) := by
  obtain ⟨f,⟨e,hf,h1,h2,h3⟩|⟨e,hf,h1,h2,h3⟩⟩ := TernaryChart93.close F hp hz hm he h hd hu
  · refine ⟨f,1/2,h1,h2.bound.mono (by linarith),?_⟩
    rw [threePart,ite_eq_left e,hf, show (2:ℝ)*(1/2)=1 by norm_num,add_sub_cancel_left]
    norm_num
    exact ordinary F (by linarith) h2.bound h3 (abs_nonneg _)
  · refine ⟨f,0,h1,h2.bound.mono (by linarith),?_⟩
    rw [threePart,ite_eq_right (show ε≠1 by rw [e]; norm_num),hf,mul_zero,sub_zero]
    norm_num
    exact ordinary F (by linarith) h2.bound h3 (abs_nonneg _)

theorem threeSplit (hp : p.val=3) (hz : ζ^2+ζ+1=0) (hm : 3≤m)
    (he : ε^2=1)
    (hb : ∀ t : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → Ternary.Branch F ε t m)
    (w : Pair) : Quartet F ζ X (threePart ε m w + 3*threeEnvelope (7/6)) := by
  apply thirds F hp
  intro t ht
  have h := hb t ht
  refine ⟨h.casesT,fun U hu => ⟨fun hv => ?_,fun hn => ?_⟩⟩
  · exact threeClose F hp hz hm he (h.unit hv).1 (h.unit hv).2 hu w
  · obtain ⟨v,dt,k⟩ := h.nonunit hn
    have z := envelope F hp hz (by norm_num) v dt k hu
    rwa [show (1:ℝ)/2+2*1/3=7/6 by norm_num] at z

theorem atThreeComplete : AtThree := by
  intro p hp a n r hn hr ha hb w
  rcases hn with rfl|hn
  · rw [Nat.cast_zero] at ha
    rw [ternary,ite_eq_left rfl]
    rcases hr with rfl|hr
    · rw [Nat.cast_zero] at hb
      rw [ite_eq_left rfl]
      exact threeNeither hp ha hb
    · rw [ite_eq_right (by omega : r≠0)]
      exact threeDividesB hp (by exact_mod_cast hr) hb
  · have hm : (3:ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ_[p])+1) (show 0<2 by decide)
    apply prices hX
    intro F ζ hz
    obtain ⟨ε,he,_,h,h'⟩ := threePair F hp hm ha hX
    refine ⟨_,_,threeSplit F hp hz hm he h w,
      threeSplit F hp hz hm (show (-ε)^2=1 by rw [neg_sq,he]) h' w,?_⟩
    rw [ternary,ite_eq_right (by omega : n≠0)]
    rcases sq_eq_one_iff.mp he with rfl|rfl <;> norm_num [threePart] <;> ring

end
end Read366
#print axioms Read366.threeClose
#print axioms Read366.threeSplit
#print axioms Read366.atThreeComplete
