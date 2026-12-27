import FontaineFamily93

/-! Good places p > 3. The other endpoint can be a nonunit. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t U ε ζ x y : ℂ_[p]} {a b : ℤ} {m r : ℝ}

theorem powerfulSqrtD (hp : 3 < p.val) (hr : r=0 ∨ 2 ≤ r)
    (hb : VExact p.val (b:ℂ_[p]) r) (he : X^2=(b:ℂ_[p])) :
    Integral F X := by
  have hx : VExact p.val X (r/2) := by
    rw [← he] at hb
    simpa using hb.of_pow (by decide)
  have hv := hx.bound.mono (show 0 ≤ r/2 by rcases hr with e|e <;> linarith)
  refine ⟨hv,?_⟩
  rcases hr with e|e
  · have v : VExact p.val X 0 := by simpa [e] using hx
    exact unitSqrtD F (a:=b-1) hp (by simp [he]) v
  have hj := Jet93.log_two (logRule F) hx.ne
  change VBound p.val _ _ at hj
  rw [he] at hj
  have hl : VBound p.val (2*logD F X) (0 + (-1)) := by
    simpa using (intLog F hb).sub (hj.mono (show (-1:ℝ) ≤ 0 by norm_num))
  have h := hx.bound.mul ((unit2 hp).cancel_left hl)
  rw [mul_logD] at h
  exact h.mono (by linarith)

theorem unitsOfProduct (hx : VBound p.val x 0) (hy : VBound p.val y 0)
    (h : VExact p.val (x*y) 0) : VExact p.val x 0 ∧ VExact p.val y 0 := by
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul h.ne)
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul h.ne)
  have h1 := (hu.mul hv).unique h
  have h2 := hu.bound_iff.mp hx
  have h3 := hv.bound_iff.mp hy
  rw [show u=0 by linarith] at hu
  rw [show v=0 by linarith] at hv
  exact ⟨hu,hv⟩

theorem unitQ (hp : 3 < p.val) (ha : VExact p.val (X^2-1) 0)
    (hx : Integral F X) (he : ε^2=1) :
    VExact p.val (8*(X+ε)) 0 ∧ VBound p.val (logD F (8*(X+ε))) 0 := by
  have hε : Integral F ε := ⟨(unitSign he).bound,signD F he⟩
  have hj : VExact p.val ((X+ε)*(X-ε)) 0 := by
    rw [show (X+ε)*(X-ε)=X^2-1 by linear_combination -he]
    exact ha
  have h := (unitsOfProduct (hx.add hε).1 (hx.sub hε).1 hj).1
  have v : VExact p.val (8*(X+ε)) 0 := by simpa using (unit8 hp).mul h
  have i8 : Integral F 8 := by simpa using integralInt F 8
  exact ⟨v,by simpa [logD] using (i8.mul (hx.add hε)).2.div v⟩

theorem goodRoot (hp : 3 < p.val) (ha : VExact p.val (X^2-1) 0)
    (hx : Integral F X) (ht : t^4-8*X*t^3+18*t^2-27=0) :
    VExact p.val t 0 ∧ VBound p.val (F.D t) 0 := by
  have he : (1:ℂ_[p])^2=1 := by norm_num
  have he' : (-1:ℂ_[p])^2=1 := by norm_num
  have rel (ε : ℂ_[p]) (h : ε^2=1) : (t-ε)*(t+3*ε)^3=8*(X+ε)*t^3 :=
    sub_eq_zero.mp ((Jet93.factorization t X ε h).trans ht)
  have hu := unitSignedRoot hp le_rfl he (unitQ F hp ha hx he).1 (rel 1 he)
  have signs (ε : ℂ_[p]) (h : ε^2=1) :
      VExact p.val (t-ε) 0 ∧ VExact p.val (t+3*ε) 0 := by
    have hv : VExact p.val ((t-ε)*(t+3*ε)^3) 0 := by
      rw [rel ε h]
      simpa using (unitQ F hp ha hx h).1.mul (hu.pow 3)
    have hs : VBound p.val ((t+3*ε)^3) 0 := by
      simpa using (hu.bound.add (sign3 hp h).bound).pow 3
    have j := unitsOfProduct (hu.bound.sub (unitSign h).bound) hs hv
    exact ⟨j.1,by simpa using j.2.of_pow (by decide)⟩
  obtain ⟨hw,hv⟩ := signs 1 he
  have hn : VExact p.val (t-3*1) 0 := by
    simpa [sub_eq_add_neg] using (signs (-1) he').2
  obtain ⟨hq,hdq⟩ := unitQ F hp ha hx he
  have ej := Jet93.log_sum (depth p) (logD F) (logRule F) hw.ne hv.ne hu.ne hq.ne
    (rel 1 he) le_rfl hdq
  have data : Jet93.Data (depth p) (logD F) (t-1) (t+3*1) t (t-3*1) 0 0 0 0 0 0 :=
    ⟨Jet93.multiplier t 1,hw.bound,hv.bound,hu.bound,exactDepth hn,(unit3 hp).bound,ej⟩
  have htw : VBound p.val (F.D t-F.D (t-1)) 0 := by
    simpa using D_shift F hw.bound (unitSign he).bound (signD F he)
  have htv : VBound p.val (F.D t-F.D (t+3*1)) 0 := by
    simpa using (D_shift F hu.bound (sign3 hp he).bound (sign3D F he)).neg
  simp only [← mul_logD F] at htw htv
  have j := Jet93.substitute_t (a:=0) data htw htv (by norm_num) (by norm_num) (by norm_num)
  rw [mul_logD] at j
  exact ⟨hu,j⟩

theorem goodFamily (hp : 3 < p.val) (hr : r=0 ∨ 2 ≤ r)
    (ha : VExact p.val (X^2-1) 0)
    (hb : VExact p.val (b:ℂ_[p]) r) (he : X^2=(b:ℂ_[p]))
    (hz : ζ^2+ζ+1=0) :
    ∀ t U : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → U^3=t →
      VExact p.val t 0 ∧ VBound p.val (F.D t) 0 ∧
      VExact p.val U 0 ∧ VBound p.val (F.D U) 0 ∧
      ∃ f : Flag, f.form=1 ∧ VExact p.val (f.first ζ U) 0 ∧
        Integral F (f.chart ζ U) := by
  intro t U ht hu
  obtain ⟨vt,dt⟩ := goodRoot F hp ha (powerfulSqrtD F hp hr hb he) ht
  obtain ⟨vu,du⟩ := unitCubeD F hp hu vt dt
  exact ⟨vt,dt,vu,du,ordinaryChart F hp hz ⟨vu.bound,du⟩⟩

end
end Fontaine93
#print axioms Fontaine93.goodFamily
