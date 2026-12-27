import GaussianDepth
import RestrictWeights
import ZeroGood

/-! Gaussian point at primes at least five. On a short flag, a
nonunit numerator has depth exactly one and its jet is a unit.
Only the two outer intervals can contribute a positive gain. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Nat.Primes} (F : Fontaine p) {i s : ℂ_[p]} {t : Test p} {c w : ℝ}

private theorem shortNorm (f : Flag) (hs : flagHeight f < Bsource/2) :
    0 < f.i^2+f.j^2 ∧ f.i^2+f.j^2 ≤ 13 := by
  have h : ∀ a ∈ shortLines, 0 < a.1^2+a.2^2 ∧ a.1^2+a.2^2 ≤ 13 := by decide +kernel
  rcases shortFlag_mem f hs with he|he <;> simpa using h _ he

private theorem normDepth (hp : 5 ≤ p.val) {n : ℤ} (hn : 0 < n) (hu : n ≤ 13) :
    VExact p.val (n:ℂ_[p]) 0 ∨ (5 ≤ n ∧ VExact p.val (n:ℂ_[p]) 1) := by
  have hv : VExact p.val (n:ℂ_[p]) (padicValNat p.val n.natAbs) := by
    simpa only [padicValInt,PadicComplex.coe_eq,map_intCast] using
      (VExact.intCast (p:=p.val) hn.ne').coe
  let m := padicValNat p.val n.natAbs
  have hl : 5^m ≤ n.natAbs :=
    (Nat.pow_le_pow_left hp m).trans
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hn.ne') pow_padicValNat_dvd)
  change VExact p.val (n:ℂ_[p]) m at hv
  by_cases hz : m=0
  · left
    simpa [hz] using hv
  have he : m = 1 := by
    by_contra! h
    have l := (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ m)).trans hl
    norm_num at l
    omega
  rw [he,pow_one] at hl
  exact Or.inr ⟨by omega,by simpa [he] using hv⟩

private theorem jetFromNorm {n : ℤ} {y : ℂ_[p]} (hs : VExact p.val s 1)
    (hy : VExact p.val y 0) (dy : Integral F y)
    (hn : VExact p.val (n:ℂ_[p]) 1) (he : s*y = (n:ℂ_[p])) :
    VExact p.val (F.D s) 0 := by
  have hd := int_exact_one F hn
  rw [← he] at hd
  have err := F.D_mul s y
  rw [← norm_mul] at err
  have h := hd.sub_of_lt (show VBound p.val _ (1+0) from err.trans (hs.bound.mul hy.bound))
    (by norm_num)
  have k := h.sub_of_lt (hs.bound.mul dy.2) (by norm_num)
  have j : VExact p.val (y*F.D s) 0 := by convert k using 1; ring
  simpa only [mul_div_cancel_left₀ _ hy.ne,sub_zero] using j.div hy

theorem gaussianShort (hp : 5 ≤ p.val) (hi : i^2 = -1) (ht : Fits t 1 i)
    (hshort : flagHeight t.f < Bsource/2) :
    VExact p.val t.s 0 ∨ (3 ≤ t.f.form ∧ VExact p.val t.s 1 ∧ VExact p.val (F.D t.s) 0) := by
  obtain ⟨A,hA,ha,hb,hu⟩ := gaussianCoordinates hi ht
  let n : ℤ := t.f.i^2 + t.f.j^2
  let y := A * (((-t.f.i:ℤ):ℂ_[p])*i-t.f.j)
  have he : t.s*y = (n:ℂ_[p]) := by
    unfold y n
    rw [← mul_assoc,mul_comm t.s,hb]
    push_cast
    linear_combination -(t.f.i:ℂ_[p])^2 * hi
  have hs : t.s ≠ 0 := by
    have hh : (n:ℂ_[p]) ≠ 0 := by exact_mod_cast (shortNorm t.f hshort).1.ne'
    exact left_ne_zero_of_mul (he ▸ hh)
  obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) hs
  rcases (hc.bound_iff.mp ht.1.choose_spec.2.1).eq_or_lt with h|h
  · exact Or.inl (by rwa [h])
  have v := gaussianUnit hi
  have iv : Integral F i := ⟨v.bound,gaussianOddJet F (by omega) hi⟩
  have iy : Integral F y := by
    unfold y
    rw [ha]
    exact (((integralInt F _).mul iv).add (integralInt F _)).mul
      (((integralInt F _).mul iv).sub (integralInt F _))
  have vy : VExact p.val y 0 := by
    have vv : VExact p.val (-(2*i)*((t.f.i:ℂ_[p])+t.s*t.f.k)) 0 := by
      simpa using ((unit2 (p:=p) (by omega)).mul v).neg.mul hu
    have vu : VBound p.val (A+2*i*t.f.k) 0 := by
      exact hA.bound.add (by simpa using
        (((unit2 (p:=p) (by omega)).mul v).bound.mul (integralInt F t.f.k).1))
    have u := vv.add_of_lt (hc.bound.mul vu) (by linarith)
    have vc : VExact p.val (((-t.f.i:ℤ):ℂ_[p])*i-t.f.j) 0 := by
      convert u using 1
      push_cast
      linear_combination -hb
    simpa only [zero_add] using hA.mul vc
  have hn : VExact p.val (n:ℂ_[p]) c := by
    rw [← he]
    simpa using hc.mul vy
  obtain ⟨hn₀,hn₁⟩ := shortNorm t.f hshort
  rcases normDepth hp hn₀ hn₁ with zero|⟨h5,one⟩
  · exact (h.ne' (hn.unique zero)).elim
  rw [hn.unique one] at hc
  refine Or.inr ⟨?_,hc,jetFromNorm F hc vy iy one he⟩
  unfold Flag.form
  have h5' : 5 ≤ 2*(t.f.i^2+t.f.i*t.f.j+t.f.j^2) := by
    nlinarith [sq_nonneg (t.f.i+t.f.j)]
  omega

private theorem outerSlope (c w : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, G c (w/r)) ≤ (w/2)*Real.log (b/a) := by
  have hg : Continuous (G c) := by unfold G; fun_prop
  have hb := ha.trans_le hab
  have h : (∫ r in a..b, G c (w/r)) ≤ ∫ r in a..b, (w/2)/r := by
    apply integral_mono_on hab (hg.comp_continuousOn (continuousRatio w ha hb)).intervalIntegrable
      (continuousRatio (w/2) ha hb).intervalIntegrable
    intro r _
    exact (min_le_left ..).trans (by ring_nf; exact le_refl _)
  simp only [div_eq_mul_inv (w/2)] at h
  rwa [integral_const_mul,integral_inv_of_pos ha hb] at h

theorem unitJetCeiling (hp : 5 ≤ p.val) (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hd : VExact p.val (F.D s) 0) (hw : 0 ≤ w) (f : Flag) (hf : 3 ≤ f.form) :
    direct F s w ≤ w*flagHeight f := by
  rw [largeExact F hp hc hs hw hd.bound (.inr hd)]
  have hh := (usual F hc hs.bound hd.bound).2.1
  have h2 : (∫ r in (4/15:ℝ)..4/5, H c 0 (w/r)) ≤ 0 := by
    have hm : (∫ r in (4/15:ℝ)..4/5, H c 0 (w/r)) ≤ ∫ _ in (4/15:ℝ)..4/5, (0:ℝ) := by
      apply integral_mono_on (by norm_num)
        (hh.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))).intervalIntegrable
        intervalIntegrable_const
      intro r _
      exact (min_le_right ..).trans (min_le_left ..)
    simpa using hm
  have h1 := outerSlope c w (a:=1/5) (b:=4/15) (by norm_num) (by norm_num)
  have h3 := outerSlope c w (a:=4/5) (b:=1) (by norm_num) (by norm_num)
  have el : Real.log ((4/15)/(1/5)) + Real.log (1/(4/5)) = Real.log (5/3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have b : Real.log (5/3)/2 ≤ flagHeight f := by
    have h : (3:ℝ) ≤ f.form := by exact_mod_cast hf
    have m := Real.log_le_log (by norm_num : (0:ℝ) < (5/3)^2)
      (show (5/3:ℝ)^2 ≤ (4/3)*(f.form:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at m
    rw [flagHeight,f.height]
    push_cast at m
    linarith
  unfold bands
  linarith only [h1,h2,h3,congrArg (fun x : ℝ => (w/2)*x) el,mul_le_mul_of_nonneg_left b hw]

theorem gaussianGood (hp : 5 ≤ p.val) (hi : i^2 = -1) (ht : Fits t 1 i) :
    net t ≤ 0 := by
  have hw := ht.2.1
  have hm : t.middle ≠ true := by
    intro h
    rcases (ht.2.2 h).2 with h|h <;> omega
  have hs := ht.1.choose_spec.2.1
  have hz : direct (prism p) t.s 0 ≤ 0 := by
    have h := column_direct (prism p) hs (w:=0) (c:=0) (a:=1) le_rfl (.inl ⟨rfl,rfl⟩)
    simpa [overlap5 hp] using h
  rw [net,D,ite_eq_right hm]
  apply mul_nonpos_of_nonpos_of_nonneg _ (Real.log_natCast_nonneg _)
  apply sub_nonpos.mpr
  by_cases h : flagHeight t.f < Bsource/2
  · rcases gaussianShort (prism p) hp hi ht h with u|⟨hf,hs',hd⟩
    · exact (unitSlope _ hp u hw).trans (hz.trans (mul_nonneg hw (height_flag_pos _).le))
    · exact unitJetCeiling _ hp (by norm_num) hs' hd hw _ hf
  · have hl := mul_le_mul_of_nonneg_left (le_of_not_gt h) hw
    linarith only [directSlope (prism p) hs hw,hz,hl]

end
end Global366
#print axioms Global366.gaussianShort
#print axioms Global366.unitJetCeiling
#print axioms Global366.gaussianGood
