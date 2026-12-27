import GaussianDepth

/-! In residue characteristic two every Gaussian integer which is a
unit is congruent to one modulo i−1. On a primitive chart the slope
and its translate thus have complementary depths zero and one half. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} {i : ℂ_[p]} {t : Test p}

private theorem gaussUnitSub (hp : p.val = 2) (hi : i^2 = -1) (a b : ℤ)
    (h : VExact p.val ((a:ℂ_[p])*i+b) 0) :
    VBound p.val ((a:ℂ_[p])*i+b-1) (1/2) := by
  have even {n : ℤ} (he : 2 ∣ n) : VBound p.val (n:ℂ_[p]) (1/2) := by
    obtain ⟨z,rfl⟩ := he
    rw [Int.cast_mul,Int.cast_ofNat]
    exact ((Binary.two hp).bound.mul (integralInt (prism p) z).1).mono (by norm_num)
  have gap : VBound p.val ((a:ℂ_[p])*(i-1)) (1/2) := by
    simpa using (integralInt (prism p) a).1.mul (gaussianDiff hp hi).bound
  rcases (show 2 ∣ a+b ∨ 2 ∣ a+b-1 by omega) with he|he
  · have h' : VBound p.val ((a:ℂ_[p])*i+b) (1/2) := by
      apply (gap.add (even he)).congr
      push_cast
      ring
    have bad := h.bound_iff.mp h'
    norm_num at bad
  · apply (gap.add (even he)).congr
    push_cast
    ring

theorem gaussianContact (hp : p.val = 2) (hi : i^2 = -1) (ht : Fits t 1 i) :
    VExact p.val (t.s - t.s^2) (1/2) := by
  obtain ⟨A,hA,ha,hb,_⟩ := gaussianCoordinates hi ht
  have hs : VExact p.val t.s 0 ∨ VExact p.val t.s (1/2) := (gaussianDepth (prism p) hp hi ht).1
  rw [show t.s - t.s^2 = t.s*(1-t.s) by ring]
  rcases hs with hs|hs
  · have aa : VBound p.val (A-1) (1/2) := by
      rw [ha] at hA ⊢
      exact gaussUnitSub hp hi _ _ hA
    have bb : VBound p.val (A*t.s-1) (1/2) := by
      have hB : VExact p.val ((t.f.i:ℂ_[p])*i+((-t.f.j:ℤ):ℂ_[p])) 0 := by
        rw [Int.cast_neg,← sub_eq_add_neg,← hb]
        simpa using hA.mul hs
      simpa only [Int.cast_neg,← sub_eq_add_neg,← hb] using gaussUnitSub hp hi _ _ hB
    have v : VBound p.val (A*(1-t.s)) (1/2) := by
      apply (aa.sub bb).congr
      ring
    let f : Flag := ⟨t.f.i+t.f.k,t.f.j+t.f.l,t.f.k,t.f.l,by linear_combination t.f.det⟩
    have e : (f.i:ℂ_[p])*i-f.j = -(A*(1-t.s)) := by
      dsimp [f]
      push_cast at ha ⊢
      linear_combination ha - hb
    have z := gaussianNumerator f hp hi
    rw [e] at z
    rcases z with z|z
    · have bad := z.bound_iff.mp v.neg
      norm_num at bad
    · have h1 : VExact p.val (1-t.s) (1/2) := by
        simpa only [neg_neg,mul_div_cancel_left₀ _ hA.ne,sub_zero] using z.neg.div hA
      simpa only [zero_add] using hs.mul h1
  · have h1 := (VExact.one (p:=p.val) (K:=ℂ_[p])).sub_of_lt hs.bound (by norm_num)
    simpa only [add_zero] using hs.mul h1

end
end Global366
#print axioms Global366.gaussianContact
