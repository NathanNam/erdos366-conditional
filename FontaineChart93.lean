import FontaineLarge93

/-! Nearest flag and its actual chart in the close quartic branch, p ≥ 5. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {p : Nat.Primes} (F : Fontaine p)
variable {x y X t U ε ω ζ : ℂ_[p]} {m : ℝ}

theorem mulD (hx : VBound p.val x 0) (hy : VBound p.val y 0)
    (hdx : VBound p.val (F.D x) 0) (hdy : VBound p.val (F.D y) 0) :
    VBound p.val (F.D (x*y)) 0 := by
  have h : VBound p.val (F.D (x*y)-x*F.D y-y*F.D x) 0 := by
    have q := F.D_mul x y
    rw [← norm_mul] at q
    have hv : VBound p.val (x*y) 0 := by simpa using hx.mul hy
    exact q.trans hv
  have d1 : VBound p.val (x*F.D y) 0 := by simpa using hx.mul hdy
  have d2 : VBound p.val (y*F.D x) 0 := by simpa using hy.mul hdx
  simpa using (h.add d2).add d1

theorem subD (hx : VBound p.val x 0) (hy : VBound p.val y 0)
    (hdx : VBound p.val (F.D x) 0) (hdy : VBound p.val (F.D y) 0) :
    VBound p.val (F.D (x-y)) 0 := by
  have h := add_err F (hx.sub hy) hy
  rw [sub_add_cancel] at h
  apply ((hdx.sub hdy).sub h).congr
  ring

/-- Integral input and integral first coefficient. -/
def Integral (x : ℂ_[p]) := VBound p.val x 0 ∧ VBound p.val (F.D x) 0

variable {F} in
theorem Integral.mul (hx : Integral F x) (hy : Integral F y) : Integral F (x*y) :=
  ⟨by simpa using hx.1.mul hy.1,mulD F hx.1 hy.1 hx.2 hy.2⟩

variable {F} in
theorem Integral.add (hx : Integral F x) (hy : Integral F y) : Integral F (x+y) :=
  ⟨hx.1.add hy.1,shiftD F hx.1 hy.1 hx.2 hy.2⟩

variable {F} in
theorem Integral.sub (hx : Integral F x) (hy : Integral F y) : Integral F (x-y) :=
  ⟨hx.1.sub hy.1,subD F hx.1 hy.1 hx.2 hy.2⟩

variable {F} in
theorem Integral.sq (hx : Integral F x) : Integral F (x^2) := by
  rw [_root_.sq]
  exact hx.mul hx

theorem integralInt (z : ℤ) : Integral F (z:ℂ_[p]) := by
  have h := (JBound.intCast (p:=p.val) z).val.coe
  exact ⟨by simpa [PadicComplex.coe_eq] using h,intD F z⟩

theorem integralOne : Integral F 1 := by simpa using integralInt F 1

theorem transfer (hx : VExact p.val x m) (hy : VExact p.val y 0)
    (hdy : VBound p.val (F.D y) 0) (hm : 0 ≤ m) :
    VBound p.val (F.D (x*y)) (m-1) ↔ VBound p.val (F.D x) (m-1) := by
  have hd : VBound p.val (y*logD F y) (min 0 (m-1)) := by
    rw [mul_logD]
    exact hdy.mono (min_le_left ..)
  have h := Jet93.transfer_unit (logRule F) hx.ne hy.ne hx.bound (exactDepth hy)
    (show m-1 ≤ m by linarith) hd hm
  simp only [mul_logD] at h
  exact h

theorem cubeUnit (hw : ω^3=ε) (he : ε^2=1) : VExact p.val ω 0 := by
  have h := unitSign he
  rw [← hw] at h
  simpa using h.of_pow (by decide)

theorem zetaCube (hz : ζ^2+ζ+1=0) : ζ^3=1 := by
  linear_combination (ζ-1)*hz

theorem zetaUnit (hz : ζ^2+ζ+1=0) : VExact p.val ζ 0 :=
  cubeUnit (zetaCube hz) (by norm_num)

theorem rhoUnit (hp : 3 < p.val) (hz : ζ^2+ζ+1=0) : VExact p.val (ζ-ζ^2) 0 := by
  have h : VExact p.val ((ζ-ζ^2)^2) 0 := by
    rw [show (ζ-ζ^2)^2 = -3 by linear_combination (ζ^2-3*ζ+3)*hz]
    exact (unit3 hp).neg
  simpa using h.of_pow (by decide)

theorem integralZeta (hp : 3 < p.val) (hz : ζ^2+ζ+1=0) : Integral F ζ :=
  ⟨(zetaUnit hz).bound,(unitCubeD F hp (zetaCube hz) VExact.one (integralOne F).2).2⟩

theorem cubicFactorUnit (hp : 3 < p.val)
    (hU : VExact p.val U 0) (hw : VExact p.val ω 0)
    (hm : 0 < m) (h : VBound p.val (U-ω) m) :
    VExact p.val (U^2+U*ω+ω^2) 0 := by
  have h3 : VExact p.val (3*ω^2) 0 := by simpa using (unit3 hp).mul (hw.pow 2)
  have h2 : VExact p.val (2*ω) 0 := by simpa using (unit2 hp).mul hw
  have j := h3.add_of_lt (h.mul (hU.bound.add h2.bound)) (by linarith)
  rwa [show 3*ω^2+(U-ω)*(U+2*ω)=U^2+U*ω+ω^2 by ring] at j

/-- A positive contact with any flag improves to the full order m. -/
theorem upgradeContact (hp : 3 < p.val) (he : ε^2=1) (hU : VExact p.val U 0)
    (hw : ω^3=ε) (h : VExact p.val (U^3-ε) m)
    {r : ℝ} (hr : 0 < r) (hc : VBound p.val (U-ω) r) : VExact p.val (U-ω) m := by
  have h1 := cubicFactorUnit hp hU (cubeUnit hw he) hr hc
  have h2 := h.div h1
  rw [show U^3-ε=(U-ω)*(U^2+U*ω+ω^2) by rw [← hw]; ring,
    mul_div_cancel_right₀ _ h1.ne,sub_zero] at h2
  exact h2

theorem nearestFlag (hp : 3 < p.val) (hm : 0 < m) (he : ε^2=1)
    (hz : ζ^2+ζ+1=0) (hU : VExact p.val U 0) (h : VExact p.val (U^3-ε) m) :
    ∃! ω : ℂ_[p], ω^3=ε ∧ VExact p.val (U-ω) m := by
  have hz3 := zetaCube hz
  have e1 : ε^3 = ε := by rw [pow_succ,he,one_mul]
  have e2 : (ζ*ε)^3 = ε := by rw [mul_pow,hz3,e1,one_mul]
  have e3 : (ζ^2*ε)^3 = ε := by rw [mul_pow,← pow_mul,mul_comm (2:ℕ),pow_mul,hz3,e1,one_pow,one_mul]
  have heq : (U-ε)*(U-ζ*ε)*(U-ζ^2*ε) = U^3-ε := by
    rw [mul_assoc,show (U-ζ*ε)*(U-ζ^2*ε)=U^2+U*ε+ε^2 by
      linear_combination -U*ε*hz + ε^2*hz3]
    linear_combination -e1
  have hprod := h
  rw [← heq] at hprod
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul (left_ne_zero_of_mul hprod.ne))
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul (left_ne_zero_of_mul hprod.ne))
  obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul hprod.ne)
  have sum := ((ha.mul hb).mul hc).unique hprod
  have hsome : ∃ ω : ℂ_[p], ω^3=ε ∧ VExact p.val (U-ω) m := by
    by_cases h1 : 0 < a
    · exact ⟨ε,e1,upgradeContact hp he hU e1 h h1 ha.bound⟩
    by_cases h2 : 0 < b
    · exact ⟨ζ*ε,e2,upgradeContact hp he hU e2 h h2 hb.bound⟩
    exact ⟨ζ^2*ε,e3,upgradeContact hp he hU e3 h (by linarith) hc.bound⟩
  obtain ⟨ω,hw,hcω⟩ := hsome
  refine ⟨ω,⟨hw,hcω⟩,?_⟩
  rintro μ ⟨hμ,hcμ⟩
  have i : VBound p.val (μ-ω) m := by
    apply (hcω.bound.sub hcμ.bound).congr
    ring
  have j := cubicFactorUnit hp (cubeUnit hμ he) (cubeUnit hw he) hm i
  have z : (μ-ω)*(μ^2+μ*ω+ω^2)=0 := by linear_combination hμ-hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right j.ne)

theorem contactD (hp : 3 < p.val) (hm : 0 < m) (he : ε^2=1)
    (hU : VExact p.val U 0) (hdU : VBound p.val (F.D U) 0)
    (hw : ω^3=ε) (hc : VExact p.val (U-ω) m)
    (hd : VBound p.val (F.D (U^3-ε)) (m-1)) :
    VBound p.val (F.D (U-ω)) (m-1) := by
  have hw0 := cubeUnit hw he
  have hwi : Integral F ω :=
    ⟨hw0.bound,(unitCubeD F hp hw (unitSign he) (signD F he)).2⟩
  have hui : Integral F U := ⟨hU.bound,hdU⟩
  have hg := cubicFactorUnit hp hU hw0 hm hc.bound
  have hgi := (hui.sq.add (hui.mul hwi)).add hwi.sq
  apply (transfer F hc hg hgi.2 hm.le).mp
  rwa [show (U-ω)*(U^2+U*ω+ω^2)=U^3-ε by rw [← hw]; ring]

structure Flag where
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ
  det : i*l-j*k=1

namespace Flag
variable (f : Flag)

def first (ζ U : ℂ_[p]) := (1-U)*f.l-(ζ-ζ^2*U)*f.k
def second (ζ U : ℂ_[p]) := (f.i:ℂ_[p])*(ζ-ζ^2*U)-f.j*(1-U)
def chart (ζ U : ℂ_[p]) := f.second ζ U / f.first ζ U
def coeff (ζ : ℂ_[p]) := (f.j:ℂ_[p])-f.i*ζ^2

theorem integralFirst (hz : Integral F ζ) (hU : Integral F U) :
    Integral F (f.first ζ U) :=
  (((integralOne F).sub hU).mul (integralInt F f.l)).sub
    ((hz.sub (hz.sq.mul hU)).mul (integralInt F f.k))

theorem integralCoeff (hz : Integral F ζ) :
    Integral F (f.coeff ζ) :=
  (integralInt F f.j).sub ((integralInt F f.i).mul hz.sq)

theorem coeff_mul (hf : f.second ζ ω=0) :
    f.coeff ζ * f.first ζ ω = ζ-ζ^2 := by
  have det : (f.i:ℂ_[p])*f.l-f.j*f.k=1 := by exact_mod_cast f.det
  unfold coeff first
  unfold second at hf
  linear_combination (ζ-ζ^2)*det + (ζ^2*f.k-f.l)*hf

theorem coeffUnit (hp : 3 < p.val) (hz : ζ^2+ζ+1=0)
    (hw : VExact p.val ω 0) (hdw : VBound p.val (F.D ω) 0)
    (hf : f.second ζ ω=0) :
    VExact p.val (f.coeff ζ) 0 ∧ VExact p.val (f.first ζ ω) 0 := by
  have h : VExact p.val (f.coeff ζ * f.first ζ ω) 0 := by
    rw [f.coeff_mul hf]
    exact rhoUnit hp hz
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul h.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul h.ne)
  have h1 := (ha.mul hb).unique h
  have h2 := ha.bound_iff.mp (f.integralCoeff F (integralZeta F hp hz)).1
  have h3 := hb.bound_iff.mp (f.integralFirst F (integralZeta F hp hz) ⟨hw.bound,hdw⟩).1
  rw [show a=0 by linarith] at ha
  rw [show b=0 by linarith] at hb
  exact ⟨ha,hb⟩

/-- Any primitive integral oriented chart through the chosen flag works. -/
theorem closeChart (hp : 3 < p.val) (hm : 0 < m) (he : ε^2=1)
    (hz : ζ^2+ζ+1=0) (hU : VExact p.val U 0) (hdU : VBound p.val (F.D U) 0)
    (hw : ω^3=ε) (hc : VExact p.val (U-ω) m) (hf : f.second ζ ω=0)
    (hd : VBound p.val (F.D (U^3-ε)) (m-1)) :
    VExact p.val (f.first ζ U) 0 ∧ VExact p.val (f.chart ζ U) m ∧
      VBound p.val (F.D (f.chart ζ U)) (m-1) := by
  have hu : Integral F U := ⟨hU.bound,hdU⟩
  have hw' := unitCubeD F hp hw (unitSign he) (signD F he)
  have zi := integralZeta F hp hz
  obtain ⟨cv,aw⟩ := f.coeffUnit F hp hz hw'.1 hw'.2 hf
  have ci := f.integralCoeff F zi
  have ai := f.integralFirst F zi hu
  have av : VExact p.val (f.first ζ U) 0 := by
    have b := ((zi.sq.mul (integralInt F f.k)).sub (integralInt F f.l)).1
    have v := aw.add_of_lt (hc.bound.mul b) (by linarith)
    rw [show f.first ζ ω + (U-ω)*(ζ^2*f.k-f.l)=f.first ζ U by unfold first; ring] at v
    exact v
  have eb : f.second ζ U = (U-ω)*f.coeff ζ := by
    unfold second coeff
    unfold second at hf
    linear_combination hf
  have bv : VExact p.val (f.second ζ U) m := by
    rw [eb]
    simpa using hc.mul cv
  have bd : VBound p.val (F.D (f.second ζ U)) (m-1) := by
    rw [eb]
    exact (transfer F hc cv ci.2 hm.le).mpr (contactD F hp hm he hU hdU hw hc hd)
  have sv : VExact p.val (f.chart ζ U) m := by
    simpa [chart] using bv.div av
  refine ⟨av,sv,(transfer F sv av ai.2 hm.le).mp ?_⟩
  rwa [chart,div_mul_cancel₀ _ av.ne]

end Flag

theorem closeBranch (hp : 3 < p.val) (hm : 0 < m) (he : ε^2=1)
    (hz : ζ^2+ζ+1=0) (hU : VExact p.val U 0) (hdU : VBound p.val (F.D U) 0)
    (h : VExact p.val (U^3-ε) m) (hd : VBound p.val (F.D (U^3-ε)) (m-1)) :
    ∃! ω : ℂ_[p], ω^3=ε ∧ VExact p.val (U-ω) m ∧
      ∀ f : Flag, f.second ζ ω=0 →
        VExact p.val (f.first ζ U) 0 ∧ VExact p.val (f.chart ζ U) m ∧
          VBound p.val (F.D (f.chart ζ U)) (m-1) := by
  obtain ⟨ω,⟨hw,hc⟩,hw'⟩ := nearestFlag hp hm he hz hU h
  exact ⟨ω,⟨hw,hc,fun f hf => f.closeChart F hp hm he hz hU hdU hw hc hf hd⟩,
    fun _ hμ => hw' _ ⟨hμ.1,hμ.2.1⟩⟩

end
end Fontaine93

#print axioms Fontaine93.nearestFlag
#print axioms Fontaine93.contactD
#print axioms Fontaine93.Flag.closeChart
#print axioms Fontaine93.closeBranch
