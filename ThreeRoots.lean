import ThreeBase

/-! At v(a)=0 the two signs together give depth τ for both t+3 and
    t−3. This replaces the separate derivative calculation. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t ε : ℂ_[p]} {b : ℤ} {r τ : ℝ}
namespace Ternary

theorem unitQ (hp : p.val=3) (ha : VExact p.val (X^2-1) 0)
    (hx : Integral F X) (he : ε^2=1) :
    VExact p.val (8*(X+ε)) 0 ∧ VBound p.val (logD F (8*(X+ε))) 0 := by
  have hε : Integral F ε := ⟨(unitSign he).bound,signD F he⟩
  have hj : VExact p.val ((X+ε)*(X-ε)) 0 := by
    rw [show (X+ε)*(X-ε)=X^2-1 by linear_combination -he]
    exact ha
  have h := (unitsOfProduct (hx.add hε).1 (hx.sub hε).1 hj).1
  have v : VExact p.val (8*(X+ε)) 0 := by simpa using (eight hp).mul h
  have i8 : Integral F 8 := by simpa using integralInt F 8
  exact ⟨v,by simpa [logD] using (i8.mul (hx.add hε)).2.div v⟩

theorem signThree (hp : p.val=3) (he : ε^2=1) :
    VExact p.val (3*ε) 1 := by simpa using (three hp).mul (unitSign he)

theorem flat (hp : p.val=3) (ha : VExact p.val (X^2-1) 0)
    (hx : Integral F X) (ht : t^4-8*X*t^3+18*t^2-27=0)
    (vt : VExact p.val t τ) (hl : 0 ≤ τ) (hu : τ ≤ 1) :
    VBound p.val (F.D t) 0 ∧ VExact p.val (t-1) 0 := by
  have rel (ε : ℂ_[p]) (he : ε^2=1) : (t-ε)*(t+3*ε)^3=8*(X+ε)*t^3 :=
    sub_eq_zero.mp ((Jet93.factorization t X ε he).trans ht)
  have signs (ε : ℂ_[p]) (he : ε^2=1) :
      VExact p.val (t-ε) 0 ∧ VExact p.val (t+3*ε) τ := by
    have h := (unitQ F hp ha hx he).1.mul (vt.pow 3)
    rw [← rel ε he] at h
    have hh := h.ne
    obtain ⟨x,hw⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hh)
    obtain ⟨y,hv⟩ := VExact.exists (p:=p.val)
      (show t+3*ε ≠ 0 by
        intro hg
        exact hh (by rw [hg,zero_pow (by decide),mul_zero]))
    have e := (hw.mul (hv.pow 3)).unique h
    norm_num at e
    have h1 := hw.bound_iff.mp ((vt.bound.mono hl).sub (unitSign he).bound)
    have h2 := hv.bound_iff.mp (vt.bound.add ((signThree hp he).bound.mono hu))
    rw [show x=0 by linarith] at hw
    rw [show y=τ by linarith] at hv
    exact ⟨hw,hv⟩
  have he : (1:ℂ_[p])^2=1 := by norm_num
  obtain ⟨hw,hv⟩ := signs 1 he
  have hn : VExact p.val (t-3*1) τ := by
    simpa [sub_eq_add_neg] using (signs (-1) (by norm_num)).2
  obtain ⟨hq,hdq⟩ := unitQ F hp ha hx he
  have ej := Jet93.log_sum (depth p) (logD F) (logRule F) hw.ne hv.ne vt.ne hq.ne
    (rel 1 he) le_rfl hdq
  have data : Jet93.Data (depth p) (logD F) (t-1) (t+3*1) t (t-3*1) 0 τ τ τ 1 0 :=
    ⟨Jet93.multiplier t 1,hw.bound,hv.bound,vt.bound,exactDepth hn,(three hp).bound,ej⟩
  have htw : VBound p.val (F.D t-F.D (t-1)) 0 := by
    simpa using D_shift F hw.bound (unitSign he).bound (signD F he)
  have htv : VBound p.val (F.D t-F.D (t+3*1)) 0 := by
    simpa using (D_shift F (vt.bound.mono hl)
      ((signThree hp he).bound.mono (by norm_num)) (sign3D F he)).neg
  simp only [← mul_logD F] at htw htv
  have j := Jet93.substitute_t (a:=0) data htw htv (by linarith) (by linarith) (by linarith)
  rw [mul_logD] at j
  exact ⟨j,hw⟩

end Ternary

theorem threeB (hp : p.val=3) (hr : 2 ≤ r)
    (hb : VExact p.val (b:ℂ_[p]) r) (hX : X^2=(b:ℂ_[p]))
    (ht : t^4-8*X*t^3+18*t^2-27=0) :
    VExact p.val t (3/4) ∧ VBound p.val (F.D t) 0 ∧ VExact p.val (t-1) 0 := by
  obtain ⟨vx,dx⟩ := Ternary.sqrtD F hp (Or.inr hr) hb hX
  have ha : VExact p.val (X^2-1) 0 := by
    have hj := (VExact.one (p:=p.val) (K:=ℂ_[p])).neg.add_of_lt (vx.pow 2).bound
      (by norm_num; linarith)
    rwa [add_comm,← sub_eq_add_neg] at hj
  obtain ⟨τ,vt,hτ,-⟩ := Ternary.tau hp vx ht
  rw [hτ (by linarith)] at vt
  exact ⟨vt,Ternary.flat F hp ha ⟨vx.bound.mono (by linarith),dx⟩ ht vt
    (by norm_num) (by norm_num)⟩

theorem threeBoth (hp : p.val=3) (ha : VExact p.val (X^2-1) 0)
    (hb : VExact p.val (b:ℂ_[p]) 0) (hX : X^2=(b:ℂ_[p]))
    (ht : t^4-8*X*t^3+18*t^2-27=0) :
    (VExact p.val t 0 ∨ VExact p.val t 1) ∧
      VBound p.val (F.D t) 0 ∧ VExact p.val (t-1) 0 := by
  obtain ⟨vx,dx⟩ := Ternary.sqrtD F hp (Or.inl rfl) hb hX
  norm_num at vx
  obtain ⟨τ,vt,-,hτ⟩ := Ternary.tau hp vx ht
  refine ⟨?_,Ternary.flat F hp ha ⟨vx.bound,dx⟩ ht vt ?_ ?_⟩
  all_goals rcases hτ rfl with e|e <;> subst τ <;> first | exact Or.inl vt | exact Or.inr vt | norm_num

end
end Fontaine93
#print axioms Fontaine93.Ternary.flat
#print axioms Fontaine93.threeB
#print axioms Fontaine93.threeBoth
