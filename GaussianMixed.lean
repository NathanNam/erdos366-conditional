import Bridge366

/-! Binary shifted columns. An exact lifted relation at the first slot
gives a pure column in its first kernel. Pairing any first output at the
next slot with a derivative column costs one unit of depth for each
earlier layer that has to be killed. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {U : F.A} {x c z : ℝ}

private theorem mixedShift (hp : p.val=2) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2)) :
    VExact p.val (F.atShift 1 U) x := by
  simpa only [pow_one,show (p.val:ℝ)=2 by exact_mod_cast hp,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using shifted_depth F ht hu 1

private theorem mixedContact : VExact p.val (F.atShift 1 (F.ξ 0)) 1 := by
  simpa only [min_eq_left (pgt p).le] using contact F 0 1 (up (p:=p) 0) (pgt p).ne'

private theorem mixedValue (j : ℕ) (B : F.A) (X : Col F) :
    value F j (U^2) s (B • X) =
      F.dual (F.frob j B) * value F j (U^2) s X := by
  change value F j (U^2) s (B * X.1,B * X.2) = _
  simp only [value,map_mul]
  ring

private theorem mixedStep (X : Col F) :
    K1 F s U 0 (F.ξ 0 • X) ∧
    second F 0 (U^2) s (F.ξ 0 • X) = first F 0 (U^2) s X := by
  simp [K1,first,second,mixedValue]

theorem gaussianOne (s : ℂ_[p]) (U : F.A) (X : Col F) :
    K1 F s U 0 (F.ξ 0 ^ 1 • X) := by
  rw [pow_one]
  exact (mixedStep F X).1

theorem gaussianTwo (s : ℂ_[p]) (U : F.A) (X : Col F) :
    K2 F s U 0 (F.ξ 0 ^ 2 • X) := by
  rw [sq,mul_smul]
  have h := mixedStep F (s:=s) (U:=U) (F.ξ 0 • X)
  exact ⟨h.1,h.2.trans (mixedStep F (s:=s) (U:=U) X).1⟩

theorem gaussianRaise (hz : JSingle F s U 1 (K1 F s U 0) z) :
    JSingle F s U 1 (K2 F s U 0) (1+z) := by
  obtain ⟨X,u,hX,hu,hv⟩ := hz
  have h := mixedStep F (s:=s) (U:=U) X
  let B := F.dual (F.frob 1 (F.ξ 0))
  refine ⟨F.ξ 0 • X,B*u,⟨h.1,h.2.trans hX⟩,?_,?_⟩
  · unfold Represents at hu ⊢
    rw [mul_left_comm,hu,mixedValue]
  · rw [fst_mul,show fst B = F.atShift 1 (F.ξ 0) from F.fst_dual _]
    exact (mixedContact F).mul hv

theorem gaussianPure (hp : p.val=2) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2)) (hc : 0 ≤ c)
    (hs : VExact p.val s c) (he : VExact p.val (s-s^2) (1/2)) :
    JSingle F s U 1 (K1 F s U 0) (1/2+x-2*min x c) := by
  have hnorm := small hs.bound hc
  have hv := mixedShift F hp ht hu
  have hR : VExact p.val (F.atShift 0 (U^2)) x := by
    rw [map_pow,sq]
    simpa only [add_halves] using hu.mul hu
  have hR' : VExact p.val (F.atShift 1 (U^2)) (2*x) := by
    rw [map_pow,sq,two_mul]
    exact hv.mul hv
  have hb : F.atShift 1 (F.br 0 s) = s^2 := by
    have h := F.br_succ 0 hnorm
    rw [congrArg (fun n : ℕ => s^n) hp] at h
    exact h
  have hy : ∃ Y : Col F, U^2*Y.1 + F.br 0 s * Y.2 = 0 ∧
      VExact p.val (F.atShift 1 Y.2) (2*(x-min x c)) := by
    rcases le_total x c with h|h
    · have hn : ‖F.atShift 0 (F.br 0 s)‖ ≤ ‖F.atShift 0 (U^2)‖ := by
        rw [F.br_spec 0 hnorm,hR]
        exact hs.bound.mono h
      obtain ⟨T,hT⟩ := divides F 0 (F.T.pow_mem ht 2) (F.br_mem 0 s) hn
      refine ⟨(-T,1),by simp [hT],?_⟩
      change VExact p.val (F.atShift 1 1) _
      rw [map_one,min_eq_left h,sub_self,mul_zero]
      exact VExact.one
    · have hn : ‖F.atShift 0 (U^2)‖ ≤ ‖F.atShift 0 (F.br 0 s)‖ := by
        rw [F.br_spec 0 hnorm,hs]
        exact hR.bound.mono h
      obtain ⟨T,hT⟩ := divides F 0 (F.br_mem 0 s) (F.T.pow_mem ht 2) hn
      refine ⟨(-1,T),by simp [← hT],?_⟩
      have ht' := hR'.div (hs.pow 2)
      rw [hT,map_mul,hb,mul_div_cancel_left₀ _ (hs.pow 2).ne] at ht'
      rw [min_eq_right h,mul_sub]
      exact_mod_cast ht'
  obtain ⟨Y,hY,hvY⟩ := hy
  have hk := (pure F 0 (R:=U^2) (Y:=Y) hnorm hY).1
  have e := congrArg (F.atShift 1) hY
  rw [map_add,map_mul,map_mul,hb,map_zero] at e
  have h1 : first F 1 (U^2) s Y = (s-s^2)*F.atShift 1 Y.2 := by
    rw [first_eq]
    linear_combination e
  obtain ⟨a,ha⟩ := exists_rep F 1 hv.ne s Y
  refine ⟨Y,a,hk,ha,?_⟩
  unfold first at h1
  unfold Represents at ha
  rw [← ha,fst_mul,F.fst_dual,← Fontaine.atShift_apply] at h1
  have hv' := (he.mul hvY).div hv
  rw [← h1,mul_div_cancel_left₀ _ hv.ne] at hv'
  convert hv' using 1
  ring

/-- Raise the derivative column by the requested power of the slot-0
parameter, leaving the given first column unchanged. -/
theorem gaussianMixed {H : Col F → Prop} (hp : p.val=2) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2)) (hc : 0 ≤ c)
    (hs : VExact p.val s c) (hd : VExact p.val (F.D s) (-1))
    (k : ℕ) (hk : ∀ X : Col F, H (F.ξ 0 ^ k • X))
    (hz : JSingle F s U 1 H z) :
    JDouble F s U 1 H (z+k-1-min x (c-x)) := by
  have hv := mixedShift F hp ht hu
  have hR : VExact p.val (F.atShift 1 (U^2)) (2*x) := by
    rw [map_pow,sq,two_mul]
    exact hv.mul hv
  obtain ⟨A,Y,ha,hy,e⟩ := columns F 1 (F.T.pow_mem ht 2) hR hc hs
  have h2 := (hR.mul hd).div ha
  rw [← e,mul_div_cancel_left₀ _ ha.ne] at h2
  obtain ⟨v,hv'⟩ := exists_rep F 1 hv.ne s Y
  have hv0 := (K1_iff F hv.ne hv').mp hy
  rw [(restored F 1 hv' hv' hv0).2.2] at h2
  have h3 := h2.div hv
  rw [mul_div_cancel_left₀ _ hv.ne] at h3
  obtain ⟨X,u,hX,hu',hux⟩ := hz
  let B := F.dual (F.frob 1 (F.ξ 0 ^ k))
  have hb : VExact p.val (fst B) (k:ℝ) := by
    rw [show fst B = F.atShift 1 (F.ξ 0 ^ k) from F.fst_dual _,map_pow]
    simpa only [mul_one] using (mixedContact F).pow k
  refine ⟨X,F.ξ 0 ^ k • Y,u,B*v,hX,hk Y,hu',?_,?_,?_⟩
  · unfold Represents at hv' ⊢
    rw [mul_left_comm,hv',mixedValue]
  · rw [fst_mul,hv0,mul_zero]
  · rw [DualNumber.snd_mul,hv0,mul_zero,add_zero,← mul_neg]
    convert hux.mul (hb.mul h3) using 1
    rw [show min (2*x) c = min x (c-x) + x by
      rw [← min_add_add_right,sub_add_cancel,two_mul]]
    ring

end
end Global366
#print axioms Global366.gaussianOne
#print axioms Global366.gaussianTwo
#print axioms Global366.gaussianRaise
#print axioms Global366.gaussianPure
#print axioms Global366.gaussianMixed
