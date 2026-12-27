import ThreeRoots

/-! The signed quartic family for v(a) ≥ 3 at the prime 3. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t ε : ℂ_[p]} {a : ℤ} {m : ℝ}
namespace Ternary

theorem chooseSign (hp : p.val=3) (hm : 0 < m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1) :
    ∃ ε : ℂ_[p], ε^2=1 ∧ VExact p.val (X+ε) m ∧ VExact p.val (X-ε) 0 := by
  have hs : (X+1)*(X-1)=(a:ℂ_[p]) := by linear_combination hX
  rw [← hs] at ha
  obtain ⟨h,hx⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul ha.ne)
  obtain ⟨r,hy⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul ha.ne)
  have hj := (hx.mul hy).unique ha
  have hk : VExact p.val (X+1-(X-1)) 0 := by
    rw [show X+1-(X-1)=2 by ring]; exact two hp
  rcases difference hx hy hk with g|g|g
  · linarith
  · obtain ⟨rfl,_⟩ := g
    rw [zero_add] at hj
    subst r
    exact ⟨-1,by norm_num,by simpa only [sub_eq_add_neg] using hy,by simpa using hx⟩
  · obtain ⟨rfl,_⟩ := g
    rw [add_zero] at hj
    subst h
    exact ⟨1,by norm_num,hx,hy⟩

theorem Q_bound (hp : p.val=3) (hm : 0 < m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (he : ε^2=1) (hx : VExact p.val (X+ε) m) (hy : VExact p.val (X-ε) 0) :
    VExact p.val (8*(X+ε)) m ∧ VBound p.val (logD F (8*(X+ε))) (-1) := by
  have ux : VExact p.val X 0 := by
    have j := (unitSign he).neg.add_of_lt hx.bound hm
    rw [show -ε+(X+ε)=X by ring] at j
    exact j
  have cb : VExact p.val ((a+1:ℤ):ℂ_[p]) 0 := by
    push_cast
    rw [← hX]
    simpa using ux.pow 2
  have dx := (sqrtD F hp (Or.inl rfl) cb (X:=X) (by simpa using hX)).2
  have dy : VBound p.val (F.D (X-ε)) 0 := by
    rw [sub_eq_add_neg]
    exact shiftD F ux.bound (unitSign he).neg.bound dx
      (signD F (by rw [neg_sq,he]))
  have ly : VBound p.val (logD F (X-ε)) 0 := by simpa [logD] using dy.div hy
  have l8 : VBound p.val (logD F 8) 0 := by
    have d8 : VBound p.val (F.D 8) 0 := by simpa using intD F 8
    simpa [logD] using d8.div (eight hp)
  have lx := Chart93.log_quotient (logRule F) ha.ne hy.ne (intLog F ha)
    (ly.mono (show (-1:ℝ) ≤ 0 by norm_num))
  rw [show (a:ℂ_[p])/(X-ε)=X+ε by
    apply (div_eq_iff hy.ne).2
    linear_combination -hX + he] at lx
  exact ⟨by simpa using (eight hp).mul hx,
    Chart93.log_factor (logRule F) (eight hp).ne hx.ne
      (l8.mono (show (-1:ℝ) ≤ 0 by norm_num)) lx⟩

/-- The first alternative is the unique close unit root. -/
def Branch (ε t : ℂ_[p]) (m : ℝ) : Prop :=
  (VExact p.val t 0 ∧ VExact p.val (t-ε) m ∧ VBound p.val (F.D (t-ε)) (m-1)) ∨
    (VExact p.val t 1 ∧ VBound p.val (F.D t) 0 ∧ VExact p.val (t-1) 0)

theorem branch (hp : p.val=3) (hm : 3 ≤ m)
    (he : ε^2=1) (vx : VExact p.val X 0)
    (hQ : VExact p.val (8*(X+ε)) m) (hdQ : VBound p.val (logD F (8*(X+ε))) (-1))
    (ht : t^4-8*X*t^3+18*t^2-27=0) : Branch F ε t m := by
  obtain ⟨τ,vt,-,hτ⟩ := tau hp vx ht
  have tr := hτ rfl
  have t0 : VBound p.val t 0 := vt.bound.mono (by rcases tr with e|e <;> linarith)
  have rel : (t-ε)*(t+3*ε)^3=8*(X+ε)*t^3 :=
    sub_eq_zero.mp ((Jet93.factorization t X ε he).trans ht)
  have hu := hQ.mul (vt.pow 3)
  rw [← rel] at hu
  have hn := hu.ne
  obtain ⟨h,hw⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hn)
  obtain ⟨r,hv⟩ := VExact.exists (p:=p.val)
    (show t+3*ε ≠ 0 by
      intro h0
      exact hn (by rw [h0,zero_pow (by decide),mul_zero]))
  have sum := (hw.mul (hv.pow 3)).unique hu
  norm_num at sum
  have d1 := difference vt hw (show VExact p.val (t-(t-ε)) 0 by simpa using unitSign he)
  have d2 := difference vt hv
    (show VExact p.val (t-(t+3*ε)) 1 by simpa using (signThree hp he).neg)
  have htw : VBound p.val (F.D t-F.D (t-ε)) 0 := by
    simpa using D_shift F (t0.sub (unitSign he).bound) (unitSign he).bound (signD F he)
  have htv : VBound p.val (F.D t-F.D (t+3*ε)) 0 := by
    simpa using (D_shift F t0 ((signThree hp he).bound.mono (by norm_num)) (sign3D F he)).neg
  have hvw : VBound p.val (F.D (t+3*ε)-F.D (t-ε)) 0 := by simpa using htw.sub htv
  have ej := Jet93.log_sum (depth p) (logD F) (logRule F) hw.ne hv.ne vt.ne hQ.ne
    rel (show (-1:ℝ) ≤ 0 by norm_num) hdQ
  have data {l : ℝ} (hN : VExact p.val (t-3*ε) l) :
      Jet93.Data (depth p) (logD F) (t-ε) (t+3*ε) t (t-3*ε) h r τ l 1 (-1) :=
    ⟨Jet93.multiplier t ε,hw.bound,hv.bound,vt.bound,exactDepth hN,(three hp).bound,ej⟩
  simp only [← mul_logD F] at htw htv hvw
  rcases DepthCases93.three_with_a tr d1 d2 sum with ⟨e,g,k⟩|⟨e,g,k⟩
  · subst τ h r
    have n := vt.sub_of_lt (signThree hp he).bound (by norm_num)
    have dw := Jet93.close_odd (data n) (by norm_num) hvw htw
    rw [mul_logD] at dw
    exact Or.inl ⟨vt,hw,dw⟩
  · subst τ h r
    have h6 : VExact p.val (6*ε) 1 := by
      rw [show (6:ℂ_[p])=2*3 by norm_num,mul_assoc]
      simpa using (two hp).mul (signThree hp he)
    have n := h6.neg.add_of_lt hv.bound (by linarith)
    rw [show -(6*ε)+(t+3*ε)=t-3*ε by ring] at n
    have dt := Jet93.three_nonunit hm (data n) htw htv
    rw [mul_logD] at dt
    have v1 := (VExact.one (p:=p.val) (K:=ℂ_[p])).neg.add_of_lt vt.bound (by norm_num)
    rw [add_comm,← sub_eq_add_neg] at v1
    exact Or.inr ⟨vt,dt,v1⟩

end Ternary

theorem threeA (hp : p.val=3) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1) :
    ∃ ε : ℂ_[p], ε^2=1 ∧ VExact p.val (X+ε) m ∧
      ∀ t : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → Ternary.Branch F ε t m := by
  obtain ⟨ε,he,hx,hy⟩ := Ternary.chooseSign hp (by linarith) ha hX
  obtain ⟨hq,hd⟩ := Ternary.Q_bound F hp (by linarith) ha hX he hx hy
  have vx := (unitSign he).neg.add_of_lt hx.bound (by linarith)
  rw [show -ε+(X+ε)=X by ring] at vx
  exact ⟨ε,he,hx,fun _ ht => Ternary.branch F hp hm he vx hq hd ht⟩

end
end Fontaine93
#print axioms Fontaine93.Ternary.branch
#print axioms Fontaine93.threeA
