import TernaryChart93

/-! The close unit at three. Separate the three roots of the sign,
then control the coefficient of the displacement before taking a chart. -/
namespace TernaryChart93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Nat.Primes} (F : Fontaine p)
variable {x y ζ ε ω t U : ℂ_[p]} {m d : ℝ}

theorem nearest (hp : p.val = 3) (hz : ζ^2+ζ+1=0) (hm : 3 ≤ m)
    (he : ε^2=1) (h : VExact p.val (U^3-ε) m) :
    ∃ ω : ℂ_[p], ω^3=ε ∧ VExact p.val (U-ω) (m-1) ∧ Bound F ω (-1/2) := by
  have hz3 := zetaCube hz
  have e1 : ε^3 = ε := by rw [pow_succ,he,one_mul]
  have e2 : (ζ*ε)^3 = ε := by rw [mul_pow,hz3,e1,one_mul]
  have e3 : (ζ^2*ε)^3 = ε := by rw [mul_pow,← pow_mul,mul_comm (2:ℕ),pow_mul,hz3,e1,one_pow,one_mul]
  have heq : (U-ε)*(U-ζ*ε)*(U-ζ^2*ε) = U^3-ε := by
    rw [mul_assoc,show (U-ζ*ε)*(U-ζ^2*ε)=U^2+U*ε+ε^2 by
      linear_combination -U*ε*hz + ε^2*hz3]
    linear_combination -e1
  rw [← heq] at h
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul (left_ne_zero_of_mul h.ne))
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul (left_ne_zero_of_mul h.ne))
  obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul h.ne)
  have sum := ((ha.mul hb).mul hc).unique h
  have ab : VExact p.val (U-ε-(U-ζ*ε)) (1/2) := by
    rw [show U-ε-(U-ζ*ε)=(ζ-1)*ε by ring]
    simpa using (zetaDiff hp hz).mul (unitSign he)
  have bc : VExact p.val (U-ζ*ε-(U-ζ^2*ε)) (1/2) := by
    rw [show U-ζ*ε-(U-ζ^2*ε)=-(ζ-ζ^2)*ε by ring]
    simpa using (rho hp hz).neg.mul (unitSign he)
  have ac : VExact p.val (U-ε-(U-ζ^2*ε)) (1/2) := by
    rw [show U-ε-(U-ζ^2*ε)=-(ζ-1)*ζ^2*ε by linear_combination ε*hz3]
    simpa using ((zetaDiff hp hz).neg.mul ((zetaUnit hz).pow 2)).mul (unitSign he)
  have ei : Bound F ε (-1/2) := ⟨(unitSign he).bound,(signD F he).mono (by norm_num)⟩
  have zi := zetaBound F hp hz
  rcases DepthCases93.nearest (by linarith : 3*(1/2:ℝ)<m) sum
      (difference ha hb ab) (difference ha hc ac) (difference hb hc bc) with u|u|u
  · exact ⟨ε,e1,show VExact p.val (U-ε) (m-1) by rwa [show m-1=a by linarith],ei⟩
  · exact ⟨ζ*ε,e2,show VExact p.val (U-ζ*ε) (m-1) by rwa [show m-1=b by linarith],
      zi.mul ei (by norm_num)⟩
  · exact ⟨ζ^2*ε,e3,show VExact p.val (U-ζ^2*ε) (m-1) by rwa [show m-1=c by linarith],
      (zi.squared (by norm_num)).mul ei (by norm_num)⟩

/-- For U=ω(1+Y), obtain v(DY)≥m−2. -/
theorem displacement (hp : p.val = 3) (hm : 3 ≤ m)
    (he : ε^2=1) (hw : ω^3=ε) (hy : VExact p.val (U-ω) (m-1))
    (h : VExact p.val (U^3-ε) m) (hd : VBound p.val (F.D (U^3-ε)) (m-1)) :
    ∃ Y : ℂ_[p], U=ω*(1+Y) ∧ VExact p.val Y (m-1) ∧
      VBound p.val (F.D Y) (m-2) := by
  let Y := (U-ω)/ω
  let H := (U^3-ε)/ε
  have ew := cubeUnit hw he
  have es := unitSign he
  have ey : VExact p.val Y (m-1) := by simpa only [Y,sub_zero] using hy.div ew
  have eh : VExact p.val H m := by simpa only [H,sub_zero] using h.div es
  have hd' : VBound p.val (F.D H) (m-1) := by
    apply (transfer F eh es (signD F he) (by linarith)).mp
    rwa [show H*ε=U^3-ε from div_mul_cancel₀ _ es.ne]
  have eu : U=ω*(1+Y) := by unfold Y; rw [mul_add,mul_one,mul_div_cancel₀ _ ew.ne];ring
  have eg : VExact p.val (1+Y) 0 := VExact.one.add_of_lt ey.bound (by linarith)
  have eq : 3*Y+3*Y^2+Y^3=H := by
    apply mul_right_cancel₀ es.ne
    rw [show H*ε=U^3-ε from div_mul_cancel₀ _ es.ne,eu,mul_pow,hw]
    ring
  have d3 : VBound p.val (F.D (3:ℂ_[p])) 0 := by simpa using intD F 3
  have dm : VBound p.val (F.D (-3:ℂ_[p])) 0 := by simpa using intD F (-3)
  have dY := Chart93.close_Y (logRule F) (fourRule F) hm ey.ne eh.ne (three hp).ne
    ey.bound (exactDepth eh) (exactDepth (three hp)) (three hp).neg.bound (exactDepth eg)
    (by rw [mul_logD]; exact d3) (by rw [mul_logD]; exact dm)
    (by rw [mul_logD]; exact hd') eq
  rw [mul_logD] at dY
  exact ⟨Y,eu,ey,dY⟩

end
end TernaryChart93
#print axioms TernaryChart93.nearest
#print axioms TernaryChart93.displacement
