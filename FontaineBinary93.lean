import FontaineGood93

/-! At p = 2 and even B. The coefficient of 4ε has depth two. -/
namespace Fontaine93.Binary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t U ε ζ x y : ℂ_[p]} {a b : ℤ} {m r : ℝ}

theorem two (hp : p.val=2) : VExact p.val (2:ℂ_[p]) 1 := by
  have h := (VExact.prime (p:=p.val) Nat.prime_two).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,ite_eq_left hp] using h

theorem three (hp : p.val=2) : VExact p.val (3:ℂ_[p]) 0 := by
  have h := (VExact.prime (p:=p.val) Nat.prime_three).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,
    ite_eq_right (by omega : p.val ≠ 3)] using h

theorem eight (hp : p.val=2) : VExact p.val (8:ℂ_[p]) 3 := by
  have h := (two hp).pow 3
  norm_num at h
  exact h

theorem fourLog (hp : p.val=2) : VBound p.val (logD F 4) 0 := by
  have h := Jet93.log_two (logRule F) (two hp).ne
  change VBound p.val _ 0 at h
  rw [show (2:ℂ_[p])^2=4 by norm_num,mul_logD] at h
  have h2 : VBound p.val (F.D 2) 0 := by simpa using intD F 2
  simpa using h.add h2

theorem four (hp : p.val=2) : VExact p.val (4:ℂ_[p]) 2 := by
  have h := (two hp).pow 2
  norm_num at h
  exact h

theorem fourSignD (hp : p.val=2) (he : ε^2=1) : VBound p.val (F.D (4*ε)) 2 := by
  have l : VBound p.val (logD F ε) 0 := by
    simpa [logD] using (signD F he).div (unitSign he)
  have h := logRule F (four hp).ne (unitSign he).ne
  change VBound p.val _ 0 at h
  have j := ((four hp).mul (unitSign he)).bound.mul ((h.add l).add (fourLog F hp))
  simpa using j

theorem eightLog (hp : p.val=2) : VBound p.val (logD F 8) (-1) := by
  have h : VExact p.val ((8 : ℤ):ℂ_[p]) 3 := by simpa using eight hp
  simpa using intLog F h

theorem sqrtD (hp : p.val=2) (hb : VExact p.val (b:ℂ_[p]) r)
    (he : X^2=(b:ℂ_[p])) :
    VExact p.val X (r/2) ∧ VBound p.val (F.D X) (r/2-2) := by
  have hx : VExact p.val X (r/2) := by
    rw [← he] at hb
    simpa using hb.of_pow (by decide)
  have hj := Jet93.log_two (logRule F) hx.ne
  change VBound p.val _ _ at hj
  rw [he] at hj
  have hl : VBound p.val (2*logD F X) (1 + (-2)) := by
    norm_num
    simpa using (intLog F hb).sub (hj.mono (show (-1:ℝ) ≤ 0 by norm_num))
  have h := hx.bound.mul ((two hp).cancel_left hl)
  rw [mul_logD,← sub_eq_add_neg] at h
  exact ⟨hx,h⟩

theorem evenQ (hp : p.val=2) (hr : 2 ≤ r)
    (hb : VExact p.val (b:ℂ_[p]) r) (he : X^2=(b:ℂ_[p])) (hs : ε^2=1) :
    VExact p.val (8*(X+ε)) 3 ∧ VBound p.val (logD F (8*(X+ε))) (-1) := by
  obtain ⟨hx,hd⟩ := sqrtD F hp hb he
  have hu := (unitSign hs).add_of_lt hx.bound (by linarith)
  rw [add_comm] at hu
  have d := D_shift F (hx.bound.mono (show 0 ≤ r/2 by linarith))
    (unitSign hs).bound (signD F hs)
  have k : VBound p.val (F.D (X+ε)) (-1) := by
    simpa using (d.mono (show (-1:ℝ) ≤ 0 by norm_num)).add (hd.mono (by linarith))
  have l : VBound p.val (logD F (X+ε)) (-1) := by simpa [logD] using k.div hu
  exact ⟨by simpa using (eight hp).mul hu,
    Chart93.log_factor (logRule F) (eight hp).ne hu.ne (eightLog F hp) l⟩

theorem unitT (hp : p.val=2) (hs : ε^2=1) {Q : ℂ_[p]} (hm : 0 ≤ m)
    (hQ : VExact p.val Q m) (rel : (t-ε)*(t+3*ε)^3=Q*t^3) : VExact p.val t 0 := by
  have h3 : VExact p.val (3*ε) 0 := by simpa using (three hp).mul (unitSign hs)
  have hn : t ≠ 0 := by
    intro e
    rw [e,zero_sub,zero_add,zero_pow (by decide),mul_zero] at rel
    exact mul_ne_zero (unitSign hs).neg.ne (pow_ne_zero 3 h3.ne) rel
  obtain ⟨τ,ht⟩ := VExact.exists (p:=p.val) hn
  have right := hQ.mul (ht.pow 3)
  rw [← rel] at right
  rcases lt_trichotomy τ 0 with e|e|e
  · have j := (ht.sub_of_lt (unitSign hs).bound e).mul ((ht.add_of_lt h3.bound e).pow 3)
    have := j.unique right
    norm_num at this
    linarith
  · rwa [e] at ht
  · have j := ((unitSign hs).neg.add_of_lt ht.bound e).mul
      ((h3.add_of_lt ht.bound e).pow 3)
    rw [add_comm (-ε),← sub_eq_add_neg,add_comm (3*ε)] at j
    have := j.unique right
    norm_num at this
    linarith

theorem rootDepth (hp : p.val=2) (hs : ε^2=1) {Q : ℂ_[p]} (hm : 0 ≤ m)
    (hQ : VExact p.val Q m) (rel : (t-ε)*(t+3*ε)^3=Q*t^3) :
    VExact p.val t 0 ∧ ∃ h r, VExact p.val (t-ε) h ∧ VExact p.val (t+3*ε) r ∧
      ((m ≤ 8 ∧ h=m/4 ∧ r=m/4) ∨
       (8 < m ∧ ((h=m-6 ∧ r=2) ∨ (h=2 ∧ r=(m-2)/3)))) := by
  have ht := unitT hp hs hm hQ rel
  have hu := hQ.mul (ht.pow 3)
  rw [← rel] at hu
  norm_num at hu
  have hn := hu.ne
  obtain ⟨h,hw⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hn)
  obtain ⟨r,hv⟩ := VExact.exists (p:=p.val)
    (show t+3*ε ≠ 0 by
      intro h0
      exact hn (by rw [h0,zero_pow (by decide),mul_zero]))
  have sum := (hw.mul (hv.pow 3)).unique hu
  norm_num at sum
  have hdif : VExact p.val ((t-ε)-(t+3*ε)) 2 := by
    rw [show (t-ε)-(t+3*ε)=-(4*ε) by ring]
    simpa using ((four hp).mul (unitSign hs)).neg
  exact ⟨ht,h,r,hw,hv,DepthCases93.two_root (difference hw hv hdif) sum⟩

theorem evenRoot (hp : p.val=2) (hs : ε^2=1) {Q : ℂ_[p]}
    (hQ : VExact p.val Q 3) (hdQ : VBound p.val (logD F Q) (-1))
    (rel : (t-ε)*(t+3*ε)^3=Q*t^3) :
    VExact p.val t 0 ∧ VExact p.val (t-ε) (3/4) ∧
      VBound p.val (F.D (t-ε)) (-1) ∧ VBound p.val (F.D t) (-1) := by
  obtain ⟨ht,h,r,hw,hv,br⟩ := rootDepth hp hs (by norm_num) hQ rel
  rcases br with ⟨_,h1,h2⟩|⟨h1,_⟩
  · subst h r
    have h2 : VExact p.val (2*ε) 1 := by simpa using (two hp).mul (unitSign hs)
    have n := hw.sub_of_lt h2.bound (by norm_num)
    rw [show t-ε-2*ε=t-3*ε by ring] at n
    have ej := Jet93.log_sum (depth p) (logD F) (logRule F) hw.ne hv.ne ht.ne hQ.ne
      rel (show (-1:ℝ) ≤ 0 by norm_num) hdQ
    have data : Jet93.Data (depth p) (logD F) (t-ε) (t+3*ε) t (t-3*ε)
        (3/4) (3/4) 0 (3/4) 0 (-1) :=
      ⟨Jet93.multiplier t ε,hw.bound,hv.bound,ht.bound,exactDepth n,(three hp).bound,ej⟩
    have h4 : VExact p.val (4*ε) 2 := by simpa using (four hp).mul (unitSign hs)
    have hvw : VBound p.val (F.D (t+3*ε)-F.D (t-ε)) (3/4) := by
      have e := add_err F hw.bound (h4.bound.mono (by norm_num))
      rw [show t-ε+4*ε=t+3*ε by ring] at e
      simpa using e.add ((fourSignD F hp hs).mono (by norm_num))
    have htw : VBound p.val (F.D t-F.D (t-ε)) 0 := by
      simpa using D_shift F (hw.bound.mono (by norm_num)) (unitSign hs).bound (signD F hs)
    simp only [← mul_logD F] at hvw htw
    have dw := Jet93.two_zero data hvw htw
    change VBound p.val _ _ at dw
    exact ⟨ht,hw,by simpa using dw,by simpa using
      (htw.mono (show (-1:ℝ) ≤ 0 by norm_num)).add dw⟩
  · norm_num at h1

theorem cubeD (hp : p.val=2) (hu : U^3=t)
    (ht : VExact p.val t 0) {d : ℝ} (hd0 : d ≤ 0) (hd : VBound p.val (F.D t) d) :
    VExact p.val U 0 ∧ VBound p.val (F.D U) d := by
  subst t
  have hv : VExact p.val U 0 := by simpa using ht.of_pow (by decide)
  have hd' : VBound p.val (U^3 * logD F (U^3)) d := by simpa using hd
  have j := Jet93.cube_transfer (logRule F) hv.ne (exactDepth (three hp))
    (exactDepth hv) (show d ≤ 3*0 by linarith) hd'
  change VBound p.val _ _ at j
  exact ⟨hv,by simpa using j⟩

end
end Fontaine93.Binary
#print axioms Fontaine93.Binary.evenQ
#print axioms Fontaine93.Binary.evenRoot
#print axioms Fontaine93.Binary.cubeD
