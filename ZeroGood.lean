import ZeroFee
import FontaineFlags93

/-! Upper bound for all admissible charts on the row (1, ζ) above
three. A positive contact is detected by the integer norm form.
When that form has depth one, the derivative is an exact unit. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {p : Nat.Primes} (F : Fontaine p)
variable {ζ s x y : ℂ_[p]} {e c b w : ℝ} {g h : ℝ → ℝ}

private theorem intPower {n : ℤ} {m : ℕ} (hn : n ≠ 0)
    (hv : VExact p.val (n:ℂ_[p]) m) : p.val^m ∣ n.natAbs := by
  have h := (VExact.intCast (p:=p.val) hn).coe
  simp only [PadicComplex.coe_eq,map_intCast] at h
  have h' : padicValNat p.val n.natAbs = m := by
    have k := h.unique hv
    unfold padicValInt at k
    exact_mod_cast k
  rw [← h']
  exact pow_padicValNat_dvd

/-- The depth-one part of the integer jet cannot vanish, by Dp = 1. -/
theorem int_exact_one {n : ℤ} (hn : VExact p.val (n:ℂ_[p]) 1) :
    VExact p.val (F.D (n:ℂ_[p])) 0 := by
  have nn : n ≠ 0 := fun h => hn.ne (by simp [h])
  have div := intPower (p:=p) (m:=1) nn (by simpa using hn)
  rw [pow_one] at div
  obtain ⟨u,hu⟩ := Int.natCast_dvd.mpr div
  have e : (n:ℂ_[p])=(p.val:ℂ_[p])*(u:ℂ_[p]) := by exact_mod_cast hu
  have hp : VExact p.val (p.val:ℂ_[p]) 1 := by
    simpa [PadicComplex.coe_eq] using (VExact.self (p:=p.val)).coe
  rw [e] at hn ⊢
  have h := hn.div hp
  rw [mul_div_cancel_left₀ _ hp.ne,sub_self] at h
  have err := F.D_mul (p.val:ℂ_[p]) (u:ℂ_[p])
  rw [← norm_mul,Dp,mul_one] at err
  have q := h.add_of_lt (show VBound p.val _ 1 from err.trans hn.bound) (by norm_num)
  have k := q.add_of_lt (hp.bound.mul (intD F u)) (by norm_num)
  convert k using 1
  ring

/-- A unit factor with integral jet cannot alter whether the first
coefficient of a small argument has depth zero. -/
private theorem product_unitD (hx : VExact p.val x 1) (hy : VExact p.val y 0)
    (dy : VBound p.val (F.D y) 0) (hd : VExact p.val (F.D (x*y)) 0) :
    VExact p.val (F.D x) 0 := by
  have err := F.D_mul x y
  rw [← norm_mul] at err
  have h := hd.sub_of_lt (show VBound p.val _ (1+0) from err.trans (hx.bound.mul hy.bound))
    (by norm_num)
  have k := h.sub_of_lt (hx.bound.mul dy) (by norm_num)
  have j : VExact p.val (y*F.D x) 0 := by
    convert k using 1
    ring
  simpa only [mul_div_cancel_left₀ _ hy.ne,sub_zero] using j.div hy

theorem zero_form (f : Flag) (hz : ζ^2+ζ+1=0) :
    f.second ζ 0 * f.second (ζ^2) 0 = (f.form:ℂ_[p]) := by
  simp only [Flag.second,mul_zero,sub_zero,mul_one,Flag.form]
  push_cast
  linear_combination -(f.i:ℂ_[p])*f.j*hz+(f.i:ℂ_[p])^2*zetaCube hz

theorem zero_content (f : Flag) (hz : ζ^2+ζ+1=0)
    (ha : VExact p.val (f.first ζ 0) e) (hs : VBound p.val (f.chart ζ 0) 0) : e=0 := by
  have he : VExact p.val (1:ℂ_[p]) e := by
    have h := f.content ha hs
    have z : ‖ζ‖=1 := by simpa [VExact] using zetaUnit hz
    rw [sub_zero,mul_zero,sub_zero,z,norm_one,max_self] at h
    exact (norm_one (α:=ℂ_[p])).trans h
  exact he.unique VExact.one

/-- A rational integral flag cannot coincide with the nonrational mark.
In the positive-depth case the complementary factor is a unit, so the
integer depth is exactly the chart depth. -/
theorem good_depth (f : Flag) (hp : 5 ≤ p.val) (hz : ζ^2+ζ+1=0)
    (ha : VExact p.val (f.first ζ 0) 0) (hs : VBound p.val (f.chart ζ 0) 0) :
    VExact p.val (f.chart ζ 0) 0 ∨
      ∃ m : ℕ, 1 ≤ m ∧ VExact p.val (f.form:ℂ_[p]) m ∧
        VExact p.val (f.chart ζ 0) m ∧
          (m=1 → VExact p.val (F.D (f.chart ζ 0)) 0) := by
  have pos := f.form_pos
  have nn : f.form ≠ 0 := by omega
  have hv : VExact p.val (f.form:ℂ_[p]) (padicValInt p.val f.form) := by
    simpa only [PadicComplex.coe_eq,map_intCast] using (VExact.intCast (p:=p.val) nn).coe
  have hB : f.first ζ 0 * f.chart ζ 0 = f.second ζ 0 := mul_div_cancel₀ _ ha.ne
  have norm : f.chart ζ 0 * (f.first ζ 0 * f.second (ζ^2) 0) = (f.form:ℂ_[p]) := by
    rw [← mul_assoc,mul_comm (f.chart ζ 0),hB,zero_form f hz]
  have hne : f.chart ζ 0 ≠ 0 := fun k => hv.ne (by rw [← norm,k,zero_mul])
  obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) hne
  rcases (hc.bound_iff.mp hs).eq_or_lt with k|k
  · exact Or.inl (by rwa [k])
  right
  have h3 : 3 < p.val := by omega
  have zi := integralZeta F h3 hz
  have vd : VBound p.val (f.first (ζ^2) 0) 0 := by
    simpa only [Flag.first,mul_zero,sub_zero,one_mul] using
      ((integralInt F f.l).sub (zi.sq.mul (integralInt F f.k))).1
  have vB := ha.mul hc
  rw [hB,zero_add] at vB
  have vu : VExact p.val (f.first ζ 0 * f.second (ζ^2) 0) 0 := by
    have j := (rhoUnit h3 hz).neg.add_of_lt (vB.bound.mul vd) (by linarith)
    convert j using 1
    simp only [Flag.first,Flag.second,mul_zero,sub_zero,mul_one,one_mul]
    linear_combination (ζ^2-ζ) * (f.det_cast (K:=ℂ_[p]))
  have hv' := hc.mul vu
  rw [norm,add_zero] at hv'
  have m := hv'.unique hv
  subst c
  refine ⟨_,by exact_mod_cast (show 0 < padicValInt p.val f.form by exact_mod_cast k),hv,hc,?_⟩
  intro h1
  rw [h1,Nat.cast_one] at hc hv
  have iu : Integral F (f.first ζ 0 * f.second (ζ^2) 0) := by
    simp only [Flag.first,Flag.second,mul_zero,sub_zero,mul_one,one_mul]
    exact ((integralInt F f.l).sub (zi.mul (integralInt F f.k))).mul
      (((integralInt F f.i).mul zi.sq).sub (integralInt F f.j))
  apply product_unitD F hc vu iu.2
  rw [norm]
  exact int_exact_one F hv

private theorem fee_lower (f : Flag) (hp : 5 ≤ p.val) {m : ℕ}
    (hv : VExact p.val (f.form:ℂ_[p]) m) :
    (m:ℝ)*Real.log 5 / 2 ≤ Real.log ((4/3)*(f.form:ℝ)^2)/4 := by
  have pos := f.form_pos
  have nn : f.form ≠ 0 := by omega
  have n := Nat.le_of_dvd (Int.natAbs_pos.mpr nn) (intPower nn hv)
  have i : (5:ℤ)^m ≤ f.form := by
    have k := (Nat.pow_le_pow_left hp m).trans n
    have l : (5:ℤ)^m ≤ (f.form.natAbs:ℤ) := by exact_mod_cast k
    rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ f.form)] at l
  have f0 : (1:ℝ) ≤ f.form := by exact_mod_cast pos
  have j := Real.log_le_log (by positivity) (show (5:ℝ)^m ≤ f.form by exact_mod_cast i)
  have fj : (0:ℝ) < f.form := by linarith
  have k := Real.log_le_log (show 0 < (f.form:ℝ)^2 by positivity)
    (show (f.form:ℝ)^2 ≤ (4/3)*(f.form:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at j k
  push_cast at k
  linarith

/-- One may use repeated outputs for both layers even if the actual
derivative vanishes. This gives a universal ceiling independent of D. -/
theorem zero_repeat_cap (hc : 0 ≤ c) (hs : VExact p.val s c) (hi : Isolated F s g h) :
    ∀ x, 0 ≤ x → g x ≤ G c x ∧ h x ≤ H c c x := by
  have k (x : ℝ) (_ : 0 ≤ x) (hr : LiftShift93.Realizable F 0 x) :
      g x ≤ G c x ∧ h x ≤ H c c x := by
    obtain ⟨U,ht,hu⟩ := hr
    have hd : ∃ d, VBound p.val (F.D s) d ∧ (d=c ∨ VExact p.val (F.D s) d) ∧ d≤c := by
      by_cases q : VBound p.val (F.D s) c
      · exact ⟨c,q,Or.inl rfl,le_rfl⟩
      obtain ⟨d,h⟩ := VExact.exists (p:=p.val) (x:=F.D s)
        (fun e => q (by rw [e]; exact VBound.zero))
      exact ⟨d,h.bound,Or.inr h,(not_le.mp (h.bound_iff.not.mp q)).le⟩
    obtain ⟨d,hb,he,hc'⟩ := hd
    obtain ⟨X,Y,u,v,hX,hY,hv,hu',hprod⟩ := (sharp F 0 ht hu hc hs hb he).1
    have htest := hi.2.2 0 x U ht hu X u hX
    exact ⟨hu'.bound_iff.mp htest.1,(hprod.bound_iff.mp (htest.2 Y v hY hv)).trans
      (min_le_min le_rfl (min_le_min hc' le_rfl))⟩
  intro x hx
  exact ⟨LiftShift93.extend F 0 (f:=G c) (by unfold G;fun_prop) hi.1.continuousOn
      (fun y hy hr => (k y hy hr).1) hx,
    LiftShift93.extend F 0 (f:=H c c) (by unfold H;fun_prop) hi.2.1.continuousOn
      (fun y hy hr => (k y hy hr).2) hx⟩

theorem zero_good_total (f : Flag) (hp : 5 ≤ p.val) (hz : ζ^2+ζ+1=0)
    (ha : VExact p.val (f.first ζ 0) 0) (hs : VBound p.val (f.chart ζ 0) 0)
    (hi : Isolated F (f.chart ζ 0) g h) (hw : 0 ≤ w) :
    total g h w ((4/3)*(f.form:ℝ)^2) ≤ 0 := by
  rcases good_depth F f hp hz ha hs with h0|⟨m,hm,hv,hs',hd⟩
  · have cap := zero_repeat_cap F le_rfl h0 hi
    apply feeRate hi.1 hi.2.1 hw 0
    · intro x hx
      exact (cap x hx).1.trans ((min_le_right _ _).trans (by linarith))
    · intro x hx
      exact (cap x hx).2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    · rw [zero_mul]
      exact f.height_pos.le
  · have cap := zero_repeat_cap F (Nat.cast_nonneg m) hs' hi
    have lo := fee_lower f hp hv
    have pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    refine feeGood hi.1 hi.2.1 hw (fun x hx => (cap x hx).1.trans (min_le_left ..))
      (by nlinarith) ?_
    by_cases em : m=1
    · left
      have lim := isolated_ceiling F (Nat.cast_nonneg m) hs' (hd em) hi
      exact fun x hx => (lim x hx).2.trans
        ((min_le_right _ _).trans (min_le_left _ _))
    · right
      have m2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      exact ⟨fun x hx => (cap x hx).2.trans (min_le_left ..),by nlinarith⟩

/-- P = X has no possible positive contribution at any p ≥ 5, even
when a different primitive integral flag is chosen at every place. -/
theorem zeroGood (hp : 5 ≤ p.val) (hz : ζ^2+ζ+1=0)
    (h : Row F ζ 0 b) : b ≤ 0 := by
  obtain ⟨f,e,ha,hs,ht⟩ := h
  have eq := zero_content f hz ha hs
  subst e
  rcases ht with ⟨g,h,w,t,hw,hi,he,hb⟩|⟨h2,_⟩|⟨h3,_⟩
  · rcases he with rfl|⟨h2,_⟩
    · rw [mul_zero,sub_zero,mul_zero,add_zero] at hb
      exact hb.trans (zero_good_total F f hp hz ha hs hi hw)
    · omega
  · omega
  · omega

end
end Global366
#print axioms Global366.int_exact_one
#print axioms Global366.good_depth
#print axioms Global366.zero_repeat_cap
#print axioms Global366.zeroGood
