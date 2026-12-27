import TernaryClose93

/-! The two possible flag depths and the derivative at the close unit. -/
namespace TernaryChart93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Nat.Primes} (F : Fontaine p)
variable {x y ζ ε ω t U Y : ℂ_[p]} {m r d : ℝ} {f : Flag}

theorem smallInt (a : ℤ) : Bound F (a:ℂ_[p]) (-1/2) :=
  Bound.weaken (integralInt F a) (by norm_num)

theorem firstBound (hp : p.val = 3) (hz : ζ^2+ζ+1=0)
    (hu : Bound F U (-1/2)) (f : Flag) : Bound F (f.first ζ U) (-1/2) := by
  have zi := zetaBound F hp hz
  have h : (-1/2:ℝ) ≤ 0 := by norm_num
  have a := (Bound.weaken (integralOne F) h).sub hu h
  have b := zi.sub ((zi.squared h).mul hu h) h
  exact (a.mul (smallInt F f.l) h).sub (b.mul (smallInt F f.k) h) h

theorem coeffBound (hp : p.val = 3) (hz : ζ^2+ζ+1=0) (f : Flag) :
    Bound F (f.coeff ζ) (-1/2) := by
  have h : (-1/2:ℝ) ≤ 0 := by norm_num
  exact (smallInt F f.j).sub ((smallInt F f.i).mul ((zetaBound F hp hz).squared h) h) h

/-- The product with the conjugate is the integral norm form.
The distance to the conjugate has depth at least one half. -/
theorem coeffDepth (hp : p.val = 3) (hz : ζ^2+ζ+1=0)
    (hw : Bound F ω (-1/2)) (hf : f.second ζ ω=0)
    (hr : r ≤ 1/2) (hn : VExact p.val (f.form:ℂ_[p]) (2*r)) :
    VExact p.val (f.coeff ζ) r ∧ VExact p.val (f.first ζ ω) (1/2-r) := by
  let b : ℂ_[p] := f.j - f.i*ζ
  have en : f.coeff ζ * b = (f.form:ℂ_[p]) := by
    unfold b Flag.coeff Flag.form
    push_cast
    linear_combination -(f.i:ℂ_[p])*f.j*hz+(f.i:ℂ_[p])^2*zetaCube hz
  have hb : VBound p.val (b-f.coeff ζ) (1/2) := by
    rw [show b-f.coeff ζ = (f.i:ℂ_[p]) * -(ζ-ζ^2) by unfold b Flag.coeff;ring]
    simpa using (smallInt F f.i).1.mul (rho hp hz).neg.bound
  have hc : VExact p.val (f.coeff ζ * f.first ζ ω) (1/2) := by
    rw [f.coeff_mul hf];exact rho hp hz
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hc.ne)
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul hc.ne)
  have sum := (ha.mul hv).unique hc
  have z := hv.bound_iff.mp (firstBound F hp hz hw f).1
  rw [← en] at hn
  have e : a=r := by
    rcases lt_or_ge a (1/2) with h|h
    · have be := ha.add_of_lt hb h
      rw [add_sub_cancel] at be
      linarith [(ha.mul be).unique hn]
    · have bb := (ha.bound.mono h).add hb
      rw [add_sub_cancel] at bb
      linarith [hn.bound_iff.mp (ha.bound.mul bb)]
  rwa [← e,show 1/2-a=v by linarith, and_iff_right ha]

theorem logLow (hx : Bound F x (-1/2)) (he : VExact p.val x r) (hr : r ≤ 1/2) :
    VBound p.val (logD F x) (-1) :=
  (hx.2.div he).mono (by linarith)

theorem flag (hp : p.val = 3) (hz : ζ^2+ζ+1=0) (hm : 3 ≤ m)
    (hw : VExact p.val ω 0) (hω : Bound F ω (-1/2))
    (hu : U=ω*(1+Y)) (hy : VExact p.val Y (m-1)) (hd : VBound p.val (F.D Y) (m-2))
    (hf : f.second ζ ω=0) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hn : VExact p.val (f.form:ℂ_[p]) (2*r)) :
    VExact p.val (f.first ζ U) (1/2-r) ∧
    VExact p.val (f.chart ζ U) (m-3/2+2*r) ∧
    VBound p.val (F.D (f.chart ζ U)) (m-3/2+2*r-1) := by
  obtain ⟨cc,aa⟩ := coeffDepth F hp hz hω hf hr' hn
  have bY : Bound F Y (-1/2) :=
    ⟨hy.bound.mono (by linarith),hd.mono (by linarith)⟩
  have h : (-1/2:ℝ) ≤ 0 := by norm_num
  have bU : Bound F U (-1/2) := by
    rw [hu]
    exact hω.mul ((Bound.weaken (integralOne F) h).add bY h) h
  have hU : VExact p.val (U-ω) (m-1) := by
    rw [hu,show ω*(1+Y)-ω=ω*Y by ring]
    simpa using hw.mul hy
  have av : VExact p.val (f.first ζ U) (1/2-r) := by
    have h' := (((zetaBound F hp hz).squared h).mul (smallInt F f.k) h).sub
      (smallInt F f.l) h
    have v := aa.add_of_lt (hU.bound.mul h'.1) (by linarith)
    rwa [show f.first ζ ω + (U-ω)*(ζ^2*f.k-f.l) = f.first ζ U by unfold Flag.first; ring] at v
  have eb : f.second ζ U = (ω*Y)*f.coeff ζ := by
    rw [← show U-ω=ω*Y by rw [hu];ring]
    unfold Flag.second Flag.coeff
    unfold Flag.second at hf
    linear_combination hf
  have sv : VExact p.val (f.chart ζ U) (m-3/2+2*r) := by
    rw [Flag.chart,eb]
    convert ((hw.mul hy).mul cc).div av using 1
    ring
  have ly : VBound p.val (logD F Y) (-1) := (hd.div hy).mono (by linarith)
  have lw := logLow F hω hw (by norm_num)
  have lc := logLow F (coeffBound F hp hz f) cc hr'
  have la := logLow F (firstBound F hp hz bU f) av (by linarith)
  have lωy := Chart93.log_factor (logRule F) hw.ne hy.ne lw ly
  have lb := Chart93.log_factor (logRule F) (mul_ne_zero hw.ne hy.ne) cc.ne lωy lc
  have ls : VBound p.val (logD F (f.chart ζ U)) (-1) := by
    rw [Flag.chart,eb]
    exact Chart93.log_quotient (logRule F) (mul_ne_zero (mul_ne_zero hw.ne hy.ne) cc.ne) av.ne lb la
  refine ⟨av,sv,?_⟩
  simpa only [mul_logD,sub_eq_add_neg] using sv.bound.mul ls

/-- At the close unit the sign determines both the norm form and the
first coordinate depth. Thus the doubled content is one for the short
flag and zero for the long flag. -/
theorem close (hp : p.val = 3) (hz : ζ^2+ζ+1=0) (hm : 3 ≤ m)
    (he : ε^2=1) (h : VExact p.val (t-ε) m)
    (hd : VBound p.val (F.D (t-ε)) (m-1)) (hu : U^3=t) :
    ∃ f : Flag,
      (ε=1 ∧ f.form=1 ∧ VExact p.val (f.first ζ U) (1/2) ∧
        VExact p.val (f.chart ζ U) (m-3/2) ∧
        VBound p.val (F.D (f.chart ζ U)) (m-5/2)) ∨
      (ε= -1 ∧ f.form=3 ∧ VExact p.val (f.first ζ U) 0 ∧
        VExact p.val (f.chart ζ U) (m-1/2) ∧
        VBound p.val (F.D (f.chart ζ U)) (m-3/2)) := by
  subst t
  obtain ⟨ω,hw,vw,bw⟩ := nearest F hp hz hm he h
  obtain ⟨Y,eu,vy,dy⟩ := displacement F hp hm he hw vw h hd
  obtain ⟨f,hf,ef⟩ := explicitFlag he hz hw
  have hflag (r : ℝ) := flag (r:=r) F hp hz hm (cubeUnit hw he) bw eu vy dy hf
  refine ⟨f,?_⟩
  rcases ef with ⟨e,k⟩|⟨e,k⟩
  · have hn : VExact p.val (f.form:ℂ_[p]) (2*(0:ℝ)) := by
      rw [k,Int.cast_one,mul_zero]; exact VExact.one
    have hp' := hflag 0 le_rfl (by norm_num) hn
    rw [sub_zero,mul_zero,add_zero,show m-3/2-1=m-5/2 by ring] at hp'
    exact .inl ⟨e,k,hp'⟩
  · have hn : VExact p.val (f.form:ℂ_[p]) (2*(1/2:ℝ)) := by
      rw [k,Int.cast_ofNat,show (2*(1/2):ℝ)=1 by norm_num]; exact three hp
    have hp' := hflag (1/2) (by norm_num) le_rfl hn
    rw [sub_self,show m-3/2+2*(1/2)=m-1/2 by ring,show m-1/2-1=m-3/2 by ring] at hp'
    exact .inr ⟨e,k,hp'⟩

end
end TernaryChart93
#print axioms TernaryChart93.coeffDepth
#print axioms TernaryChart93.flag
#print axioms TernaryChart93.close
