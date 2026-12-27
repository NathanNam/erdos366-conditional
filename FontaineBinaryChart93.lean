import FontaineBinary93

/-! The binary charts allow a negative coefficient bound. -/
namespace Fontaine93.Binary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t U ε ζ ω x y : ℂ_[p]} {b : ℤ} {m r d : ℝ}

theorem rhoUnit (hp : p.val=2) (hz : ζ^2+ζ+1=0) : VExact p.val (ζ-ζ^2) 0 := by
  have h : VExact p.val ((ζ-ζ^2)^2) 0 := by
    rw [show (ζ-ζ^2)^2 = -3 by linear_combination (ζ^2-3*ζ+3)*hz]
    exact (three hp).neg
  simpa using h.of_pow (by decide)

theorem integralZeta (hp : p.val=2) (hz : ζ^2+ζ+1=0) : Integral F ζ :=
  ⟨(zetaUnit hz).bound,(cubeD F hp (zetaCube hz) VExact.one le_rfl (integralOne F).2).2⟩

theorem cubicFactorUnit (hp : p.val=2)
    (hU : VExact p.val U 0) (hw : VExact p.val ω 0)
    (hm : 0 < m) (h : VBound p.val (U-ω) m) :
    VExact p.val (U^2+U*ω+ω^2) 0 := by
  have h3 : VExact p.val (3*ω^2) 0 := by simpa using (three hp).mul (hw.pow 2)
  have h2 : VBound p.val (2*ω) 0 := ((two hp).mul hw).bound.mono (by norm_num)
  have j := h3.add_of_lt (h.mul (hU.bound.add h2)) (by linarith)
  rwa [show 3*ω^2+(U-ω)*(U+2*ω)=U^2+U*ω+ω^2 by ring] at j

/-- A positive contact with any flag improves to the full order m. -/
theorem upgradeContact (hp : p.val=2) (he : ε^2=1) (hU : VExact p.val U 0)
    (hw : ω^3=ε) (h : VExact p.val (U^3-ε) m)
    {r : ℝ} (hr : 0 < r) (hc : VBound p.val (U-ω) r) : VExact p.val (U-ω) m := by
  have h1 := cubicFactorUnit hp hU (cubeUnit hw he) hr hc
  have h2 := h.div h1
  rw [show U^3-ε=(U-ω)*(U^2+U*ω+ω^2) by rw [← hw]; ring,
    mul_div_cancel_right₀ _ h1.ne,sub_zero] at h2
  exact h2

theorem nearestFlag (hp : p.val=2) (hm : 0 < m) (he : ε^2=1)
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


def At (d : ℝ) (x : ℂ_[p]) := VBound p.val x 0 ∧ VBound p.val (F.D x) (min 0 d)

variable {F} in
theorem At.ofInt (d : ℝ) (h : Integral F x) : At F d x :=
  ⟨h.1,h.2.mono (min_le_left ..)⟩

variable {F} in
theorem At.mul (hx : At F d x) (hy : At F d y) : At F d (x*y) := by
  have hv : VBound p.val (x*y) 0 := by simpa using hx.1.mul hy.1
  have h : VBound p.val (F.D (x*y)-x*F.D y-y*F.D x) 0 := by
    have q := F.D_mul x y
    rw [← norm_mul] at q
    exact q.trans hv
  have j : VBound p.val (x*F.D y) (min 0 d) := by simpa using hx.1.mul hy.2
  have k : VBound p.val (y*F.D x) (min 0 d) := by simpa using hy.1.mul hx.2
  exact ⟨hv,by simpa using ((h.mono (min_le_left ..)).add k).add j⟩

variable {F} in
theorem At.add (hx : At F d x) (hy : At F d y) : At F d (x+y) :=
  ⟨hx.1.add hy.1,by simpa using (((add_err F hx.1 hy.1).mono (min_le_left ..)).add hy.2).add hx.2⟩

variable {F} in
theorem At.sub (hx : At F d x) (hy : At F d y) : At F d (x-y) := by
  have h := add_err F (hx.1.sub hy.1) hy.1
  rw [sub_add_cancel] at h
  refine ⟨hx.1.sub hy.1,?_⟩
  apply ((hx.2.sub hy.2).sub (h.mono (min_le_left ..))).congr
  ring

theorem transferAt (hx : VExact p.val x m) (hy : VExact p.val y 0)
    (hd : d ≤ m) (hdy : At F d y) (hm : 0 ≤ m) :
    VBound p.val (F.D (x*y)) d ↔ VBound p.val (F.D x) d := by
  have h : VBound p.val (y*logD F y) (min 0 d) := by
    rw [mul_logD]
    exact hdy.2
  have j := Jet93.transfer_unit (logRule F) hx.ne hy.ne hx.bound (exactDepth hy)
    hd h hm
  simp only [mul_logD] at j
  exact j

theorem contactD (hp : p.val=2) (hm : 0 < m) (he : ε^2=1)
    (hU : VExact p.val U 0) (hdU : At F d U)
    (hw : ω^3=ε) (hc : VExact p.val (U-ω) m) (hdm : d ≤ m)
    (hd : VBound p.val (F.D (U^3-ε)) d) :
    VBound p.val (F.D (U-ω)) d := by
  have hw0 := cubeUnit hw he
  have hwi : At F d ω := At.ofInt d
    ⟨hw0.bound,(cubeD F hp hw (unitSign he) le_rfl (signD F he)).2⟩
  have hg := cubicFactorUnit hp hU hw0 hm hc.bound
  have hgi : At F d (U^2+U*ω+ω^2) := by
    rw [sq,sq]
    exact ((hdU.mul hdU).add (hdU.mul hwi)).add (hwi.mul hwi)
  apply (transferAt F hc hg hdm hgi hm.le).mp
  rwa [show (U-ω)*(U^2+U*ω+ω^2)=U^3-ε by rw [← hw]; ring]

def Chart (ε ζ U : ℂ_[p]) (m d : ℝ) : Prop :=
  ∃ ω : ℂ_[p], ω^3=ε ∧ VExact p.val (U-ω) m ∧
    ∃ f : Flag, f.second ζ ω=0 ∧ ((ε=1 ∧ f.form=1) ∨ (ε= -1 ∧ f.form=3)) ∧
      VExact p.val (f.first ζ U) 0 ∧ VExact p.val (f.chart ζ U) m ∧
        VBound p.val (F.D (f.chart ζ U)) d

theorem chart (hp : p.val=2) (hm : 0 < m) (he : ε^2=1)
    (hz : ζ^2+ζ+1=0) (hU : VExact p.val U 0) (hdU : At F d U)
    (hc : VExact p.val (U^3-ε) m) (hdm : d ≤ m)
    (hd : VBound p.val (F.D (U^3-ε)) d) : Chart F ε ζ U m d := by
  obtain ⟨ω,⟨hw,hc'⟩,_⟩ := nearestFlag hp hm he hz hU hc
  obtain ⟨f,hf,hf'⟩ := explicitFlag he hz hw
  have hw' := cubeD F hp hw (unitSign he) le_rfl (signD F he)
  have zi := integralZeta F hp hz
  have ci := f.integralCoeff F zi
  have awi := f.integralFirst F zi ⟨hw'.1.bound,hw'.2⟩
  have caw : VExact p.val (f.coeff ζ * f.first ζ ω) 0 := by
    rw [f.coeff_mul hf]
    exact rhoUnit hp hz
  obtain ⟨cv,aw⟩ := unitsOfProduct ci.1 awi.1 caw
  have ai : At F d (f.first ζ U) :=
    (((At.ofInt d (integralOne F)).sub hdU).mul (At.ofInt d (integralInt F f.l))).sub
      (((At.ofInt d zi).sub ((At.ofInt d zi.sq).mul hdU)).mul (At.ofInt d (integralInt F f.k)))
  have av : VExact p.val (f.first ζ U) 0 := by
    have b := ((zi.sq.mul (integralInt F f.k)).sub (integralInt F f.l)).1
    have v := aw.add_of_lt (hc'.bound.mul b) (by linarith)
    rw [show f.first ζ ω + (U-ω)*(ζ^2*f.k-f.l)=f.first ζ U by unfold Flag.first; ring] at v
    exact v
  have eb : f.second ζ U = (U-ω)*f.coeff ζ := by
    unfold Flag.second Flag.coeff
    unfold Flag.second at hf
    linear_combination hf
  have bv : VExact p.val (f.second ζ U) m := by
    rw [eb]
    simpa using hc'.mul cv
  have bd : VBound p.val (F.D (f.second ζ U)) d := by
    rw [eb]
    exact (transferAt F hc' cv hdm (At.ofInt d ci) hm.le).mpr
      (contactD F hp hm he hU hdU hw hc' hdm hd)
  have sv : VExact p.val (f.chart ζ U) m := by
    simpa [Flag.chart] using bv.div av
  refine ⟨ω,hw,hc',f,hf,hf',av,sv,(transferAt F sv av hdm ai hm.le).mp ?_⟩
  rwa [Flag.chart,div_mul_cancel₀ _ av.ne]

theorem evenFamily (hp : p.val=2) (hr : 2 ≤ r)
    (hb : VExact p.val (b:ℂ_[p]) r) (he : X^2=(b:ℂ_[p])) (hz : ζ^2+ζ+1=0)
    (hs : ε^2=1) (ht : t^4-8*X*t^3+18*t^2-27=0) (hu : U^3=t) :
    VExact p.val t 0 ∧ VBound p.val (F.D t) (-1) ∧
    VExact p.val U 0 ∧ VBound p.val (F.D U) (-1) ∧ Chart F ε ζ U (3/4) (-1) := by
  obtain ⟨hQ,hdQ⟩ := evenQ F hp hr hb he hs
  have rel := sub_eq_zero.mp ((Jet93.factorization t X ε hs).trans ht)
  obtain ⟨vt,hw,dw,dt⟩ := evenRoot F hp hs hQ hdQ rel
  obtain ⟨vu,du⟩ := cubeD F hp hu vt (by norm_num) dt
  refine ⟨vt,dt,vu,du,chart F hp (by norm_num) hs hz vu ⟨vu.bound,?_⟩ ?_ (by norm_num) ?_⟩
  · exact du.mono (min_le_right ..)
  · rwa [hu]
  · rwa [hu]

end
end Fontaine93.Binary
#print axioms Fontaine93.Binary.chart
#print axioms Fontaine93.Binary.evenFamily
