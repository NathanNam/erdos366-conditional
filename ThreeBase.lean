import FontaineGood93

/-! Depths of the quartic roots in residue characteristic three. -/
namespace Fontaine93.Ternary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t x y z u : ℂ_[p]} {b : ℤ} {a c d f r χ τ : ℝ}

theorem two (hp : p.val=3) : VExact p.val (2:ℂ_[p]) 0 := by
  have h := (VExact.prime (p:=p.val) Nat.prime_two).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,
    ite_eq_right (by omega : p.val ≠ 2)] using h

theorem three (hp : p.val=3) : VExact p.val (3:ℂ_[p]) 1 := by
  have h := (VExact.prime (p:=p.val) Nat.prime_three).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,ite_eq_left hp] using h

theorem eight (hp : p.val=3) : VExact p.val (8:ℂ_[p]) 0 := by
  have h := (two hp).pow 3
  norm_num at h
  exact h

theorem eighteen (hp : p.val=3) : VExact p.val (18:ℂ_[p]) 2 := by
  have h := (two hp).mul ((three hp).pow 2)
  norm_num at h
  exact h

theorem twentySeven (hp : p.val=3) : VExact p.val (27:ℂ_[p]) 3 := by
  have h := (three hp).pow 3
  norm_num at h
  exact h

theorem sqrtD (hp : p.val=3) (hr : r=0 ∨ 2 ≤ r)
    (hb : VExact p.val (b:ℂ_[p]) r) (he : X^2=(b:ℂ_[p])) :
    VExact p.val X (r/2) ∧ VBound p.val (F.D X) 0 := by
  have hx : VExact p.val X (r/2) := by
    rw [← he] at hb
    simpa using hb.of_pow (by decide)
  refine ⟨hx,?_⟩
  have hj := Jet93.log_two (logRule F) hx.ne
  change VBound p.val _ _ at hj
  rw [he] at hj
  rcases hr with e|e
  · subst r
    norm_num at hx
    have hl : VBound p.val (logD F (b:ℂ_[p])) 0 := by simpa [logD] using (intD F b).div hb
    have h : VBound p.val (2*logD F X) (0+0) := by simpa using hl.sub hj
    simpa using hx.bound.mul ((two hp).cancel_left h)
  have hl : VBound p.val (2*logD F X) (0 + (-1)) := by
    simpa using (intLog F hb).sub (hj.mono (show (-1:ℝ) ≤ 0 by norm_num))
  have h := hx.bound.mul ((two hp).cancel_left hl)
  rw [mul_logD] at h
  exact h.mono (by linarith)

private theorem nmin (hx : VExact p.val x a) (hy : VExact p.val y c)
    (hz : VExact p.val z d) (hu : VExact p.val u f)
    (eq : x = y-z+u) : ¬(a<c ∧ a<d ∧ a<f) := by
  intro h
  have ha : a < min c (min d f) := lt_min h.1 (lt_min h.2.1 h.2.2)
  have h' : VBound p.val x (min c (min d f)) := by
    rw [eq]
    exact ((hy.bound.mono (min_le_left _ _)).sub
      (hz.bound.mono (le_trans (min_le_right _ _) (min_le_left _ _)))).add
      (hu.bound.mono (le_trans (min_le_right _ _) (min_le_right _ _)))
  exact ha.not_ge (hx.bound_iff.mp h')

theorem tau (hp : p.val=3) (hx : VExact p.val X χ)
    (ht : t^4-8*X*t^3+18*t^2-27=0) :
    ∃ τ, VExact p.val t τ ∧ (1 ≤ χ → τ=3/4) ∧ (χ=0 → τ=0 ∨ τ=1) := by
  have hn : t ≠ 0 := by
    intro e
    rw [e] at ht
    norm_num at ht
  obtain ⟨τ,vt⟩ := VExact.exists (p:=p.val) hn
  have h1 := vt.pow 4
  have h2 := ((eight hp).mul hx).mul (vt.pow 3)
  have h3 := (eighteen hp).mul (vt.pow 2)
  have h4 := twentySeven hp
  norm_num at h1 h2 h3
  have no : DepthCases93.NoUnique (4*τ) (χ+3*τ) (2+2*τ) 3 := by
    refine ⟨nmin h1 h2 h3 h4 (by linear_combination ht),?_,?_,?_⟩
    · rintro ⟨i,j,k⟩
      exact nmin h2 h1 h4 h3 (by linear_combination -ht) ⟨i,k,j⟩
    · rintro ⟨i,j,k⟩
      exact nmin h3 h2 h1 h4 (by linear_combination ht) ⟨j,i,k⟩
    · rintro ⟨i,j,k⟩
      exact nmin h4 h1 h2 h3 (by linear_combination -ht) ⟨i,j,k⟩
  refine ⟨τ,vt,fun h => DepthCases93.all_nonunit h no,fun h => ?_⟩
  subst χ
  apply DepthCases93.unit_X _ no
  by_contra! hl
  exact no.1 ⟨by linarith,by linarith,by linarith⟩

end
end Fontaine93.Ternary
#print axioms Fontaine93.Ternary.tau
#print axioms Fontaine93.Ternary.sqrtD
