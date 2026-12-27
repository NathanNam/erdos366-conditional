import GaussianDepth
import ColumnBound

/-! At 3 Frobenius interchanges i and −i. The transformed quadratic
    column annihilates both readings at one slot and gives a unit at
    the other. The first two bands pay for the last after shifting. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} (F : Fontaine p) {i s : ℂ_[p]} {t : Test p}
variable {x w l u : ℝ} {U : F.A}

private def gaussCol (f : Flag) (B : F.A) : Col F :=
  (f.i*(1-B^2)+f.j*(2*B),f.k*(1-B^2)+f.l*(2*B))

private theorem gaussValue {f : Flag} {A : ℂ_[p]} (hi : i^2 = -1)
    (hc : Chart p 1 i f s A) (j : ℕ) (B : F.A) :
    value F j 1 s (gaussCol F f B) * inl A = -(F.dual (F.frob j B) - inl i)^2 := by
  let φ : ℂ_[p] →+* DualNumber ℂ_[p] := inlHom ℂ_[p] ℂ_[p]
  have d₁ := congrArg φ hc.2.2.1
  have d₂ := congrArg φ hc.2.2.2
  have dz := congrArg φ hi
  simp only [map_add,map_mul,map_one,map_intCast,map_neg,map_pow] at d₁ d₂ dz
  simp only [value,gaussCol,one_mul,map_add,map_mul,map_one,map_intCast,map_pow,map_sub,
    map_ofNat]
  let z := F.dual (F.frob j B)
  change ((f.i * (1-z^2) + f.j * (2*z)) +
    φ s*(f.k*(1-z^2)+f.l*(2*z))) * φ A = -(z - φ i)^2
  linear_combination (1-z^2)*d₁+(2*z)*d₂+dz

theorem gaussianThreeColumns (hp : p.val=3) (hi : i^2 = -1) (ht : Fits t 1 i) :
    ∃ X Y, value F 0 1 t.s X = 0 ∧ VExact p.val (first F 1 1 t.s X) 0 ∧
      value F 1 1 t.s Y = 0 ∧ VExact p.val (first F 0 1 t.s Y) 0 := by
  obtain ⟨A,hc⟩ := ht.1
  have hA : VExact p.val A 0 := by
    have z : ‖i‖=1 := by simpa [VExact] using gaussianUnit hi
    simp only [VExact,neg_zero,Real.rpow_zero,← chart_content hc,norm_one,z,max_self]
  have kill (j : ℕ) (B : F.A) (h : F.atShift j B = i) :
      value F j 1 t.s (gaussCol F t.f B) = 0 := by
    have H := gaussValue F hi hc j B
    have hz : (F.dual (F.frob j B) - inl i)^2 = 0 := by
      apply TrivSqZeroExt.ext <;> simp [sq, ← Fontaine.atShift_apply, h]
    rw [hz,neg_zero] at H
    have hu : IsUnit (inl A : DualNumber ℂ_[p]) :=
      isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hc.1)
    exact hu.mul_left_eq_zero.mp H
  have read (j : ℕ) (B : F.A) (h : F.atShift j B = -i) :
      VExact p.val (first F j 1 t.s (gaussCol F t.f B)) 0 := by
    have e : first F j 1 t.s (gaussCol F t.f B) * A = -(F.atShift j B - i)^2 := by
      simpa only [first, fst_mul, fst_inl, fst_pow, fst_neg, fst_sub, F.fst_dual,
        Fontaine.atShift_apply] using congrArg fst (gaussValue F hi hc j B)
    have v : VExact p.val (first F j 1 t.s (gaussCol F t.f B) * A) 0 := by
      rw [e,h,show -i-i = (-2)*i by ring]
      simpa using (((TernaryChart93.two hp).neg.mul (gaussianUnit hi)).pow 2).neg
    simpa only [mul_div_cancel_right₀ _ hA.ne,sub_zero] using v.div hA
  have hi₀ := F.br_spec 0 (small (gaussianUnit hi).bound le_rfl)
  have hn₀ := F.br_spec 0 (small (gaussianUnit hi).neg.bound le_rfl)
  have hi₁ : F.atShift 1 (F.br 0 i) = -i := by
    rw [F.br_succ 0 (small (gaussianUnit hi).bound le_rfl),
      congrArg (fun n : ℕ => i^n) hp,pow_succ,hi,neg_one_mul]
  have hn₁ : F.atShift 1 (F.br 0 (-i)) = i := by
    rw [F.br_succ 0 (small (gaussianUnit hi).neg.bound le_rfl),
      congrArg (fun n : ℕ => (-i)^n) hp,pow_succ,neg_sq,hi,neg_one_mul,neg_neg]
  exact ⟨_,_,kill 0 _ hi₀,read 1 _ hi₁,kill 1 _ hn₁,read 0 _ hn₀⟩

theorem gaussianThreeUnit (hp : p.val=3) (hi : i^2 = -1) (ht : Fits t 1 i) :
    VExact p.val t.s 0 := by
  let F := prism p
  have hs := ht.1.choose_spec.2.1
  obtain ⟨X,_,hk,hv,_⟩ := gaussianThreeColumns F hp hi ht
  have hk' : first F 0 1 t.s X = 0 := by simp [first,hk]
  obtain ⟨Z,hZ,_⟩ := split_first F 0 (small hs le_rfl) hk'
  rw [elsewhere F 0 1 hZ,F.br_succ 0 (small hs le_rfl),
    congrArg (fun n : ℕ => t.s^n) hp] at hv
  have hξ : VExact p.val (F.atShift 1 (F.ξ 0)) 1 := by
    simpa only [min_eq_left (pgt p).le] using
      Read366.contact F 0 1 (up (p:=p) 0) (pgt p).ne'
  have h := hv.sub_of_lt (hξ.bound.mul (lo F 1 Z)) (by norm_num)
  rw [add_sub_cancel_right,show t.s-t.s^3=t.s*(1-t.s^2) by ring] at h
  have hs2 : VBound p.val (1-t.s^2) 0 :=
    VExact.one.bound.sub (by simpa using hs.pow 2)
  have b : VBound p.val (t.s*(1-t.s^2)) 0 := by simpa using hs.mul hs2
  exact (unitsOfProduct hs hs2 (unitsOfProduct b (lo F 1 X.2) h).1).1

theorem gaussianThreeBack (hp : p.val=3) (hi : i^2 = -1) (ht : Fits t 1 i) :
    back F t.s ≤ 0 := by
  obtain ⟨X,Y,hX,rX,hY,rY⟩ := gaussianThreeColumns F hp hi ht
  have base (j : ℕ) : Double F j t.s (fun _ => True) 0 := by
    refine ⟨(1,0),_,trivial,trivial,(axisStep F t.s j 1).1,?_⟩
    rw [axisFirst,(axisStep F t.s j 1).2,map_one,one_mul]
    exact VExact.one
  have a21 : A21 F t.s 0 :=
    ⟨0,0,base 0,⟨X,by simp [K,first,second,hX],rX⟩,by simp⟩
  have a12 : A12 F t.s 0 :=
    ⟨0,0,base 1,⟨Y,by simp [K,first,second,hY],rY⟩,by simp⟩
  apply (backMin F t.s ht.1.choose_spec.2.1).2
  rw [backSet,ite_eq_right (show p.val ≠ 2 by omega)]
  exact ⟨0,0,0,base 0,a21,a12,by norm_num⟩

private theorem shiftedGauss {Y : Col F} (hk : value F 0 1 s Y = 0)
    (hv : VExact p.val (first F 1 1 s Y) 0)
    (hu : VExact p.val (F.atShift 1 U) x) :
    JSingle F s U 1 (K2 F s U 0) x ∧
    JDouble F s U 1 (K1 F s U 0) (2*x) := by
  let X : Col F := (Y.1,U^2*Y.2)
  let z := F.dual (F.frob 1 U) * value F 1 1 s Y
  have h (j : ℕ) : value F j (U^2) s X =
      (F.dual (F.frob j U))^2 * value F j 1 s Y := by
    simp only [value,X,map_mul,map_pow,one_mul]
    ring
  have h0 : K2 F s U 0 X := by simp [K2,K1,first,second,h,hk]
  have hz : Represents F 1 U s X z := by
    rw [Represents,h,sq,mul_assoc]
  have ev : VExact p.val (fst z) x := by
    rw [show z = F.dual (F.frob 1 U) * value F 1 1 s Y by rfl,
      fst_mul,F.fst_dual,← Fontaine.atShift_apply]
    simpa only [add_zero,first] using hu.mul hv
  let W : Col F := (F.ξ 1*X.1,F.ξ 1*X.2)
  have hw (j : ℕ) : value F j (U^2) s W =
      F.dual (F.frob j (F.ξ 1))*value F j (U^2) s X := by
    simp only [value,W,map_mul]
    ring
  have hW : K1 F s U 0 W := by simp [K1,first,hw,h,hk]
  have hr : Represents F 1 U s W (F.dual F.param*z) := by
    rw [Represents,hw,F.frob_ξ,mul_left_comm]
    rw [show F.dual (F.frob 1 U)*z=value F 1 (U^2) s X from hz]
  refine ⟨⟨X,z,h0,hz,ev⟩,⟨X,W,z,_,h0.1,hW,hz,hr,by simp,?_⟩⟩
  rw [DualNumber.snd_mul,F.fst_dual,F.θ_param,F.snd_dual_param,zero_mul,
    zero_add,neg_one_mul,neg_neg,two_mul]
  exact ev.mul ev

theorem gaussianThreeWords (hp : p.val=3) (hi : i^2 = -1) (ht : Fits t 1 i)
    (hU : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) :
    J2 F t.s U (-x) ∧ J21 F t.s U (-x/2) ∧ J12 F t.s U (x/2) := by
  obtain ⟨X,_,hk,rX,_⟩ := gaussianThreeColumns F hp hi ht
  have hs := gaussianThreeUnit hp hi ht
  obtain ⟨a,b,_⟩ := columnWitness F hU hu (a:= -1) (.inr ⟨hs,rfl⟩)
  have hu1 := shifted_depth F hU hu 1
  rw [pow_one,show (p.val:ℝ)=3 by exact_mod_cast hp] at hu1
  obtain ⟨d,e⟩ := shiftedGauss F hk rX hu1
  refine ⟨by simpa using b,⟨_,_,b,d,?_⟩,⟨_,_,a,e,?_⟩⟩ <;>
    rw [show (p.val:ℝ)=3 by exact_mod_cast hp] <;> ring

private theorem gaussCell {J : F.A → ℝ → Prop} (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    (hw : 0 ≤ w) (hl : 0 < l) (hlu : l < u) (g : ℝ → ℝ) (k : ℝ)
    (hg : Continuous g) (hk : ∀ r ∈ Set.Icc l u, g (w/r) ≤ k)
    (h : ∀ r ∈ Set.Icc l u, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
      J U (g (w/r))) :
    cell F J w l u ≤ (u-l)*k := by
  have hc := hg.comp_continuousOn (continuousRatio w hl (hl.trans hlu))
  have e := cell_upper F s J hs hj (fun r => g (w/r)) 0 hl hlu hw hc
    (by simpa only [add_zero] using h)
  have a : (∫ r in l..u, g (w/r)) ≤ (∫ _ in l..u, k) :=
    intervalIntegral.integral_mono_on hlu.le hc.intervalIntegrable intervalIntegrable_const hk
  rw [intervalIntegral.integral_const,smul_eq_mul] at a
  simpa only [mul_zero,add_zero] using e.trans (add_le_add_left a _)

theorem gaussianThreeDirect (hp : p.val=3) (hi : i^2 = -1) (ht : Fits t 1 i) :
    direct F t.s t.w ≤ -t.w/15 := by
  have hw := ht.2.1
  have hs := ht.1.choose_spec.2.1
  have h1 := gaussCell F (J:=J2 F t.s) (l:=1/3) (u:=3/5) hs (by simp) hw
    (by norm_num) (by norm_num) (fun x => -x) (-t.w) (by fun_prop)
    (by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hr1 : r ≤ 1 := by linarith [hr.2]
      exact neg_le_neg (by simpa using div_le_div_of_nonneg_left hw hr0 hr1))
    (fun _ _ _ hU hu => (gaussianThreeWords F hp hi ht hU hu).1)
  have h2 := gaussCell F (J:=J21 F t.s) (l:=3/5) (u:=4/5) hs (by simp) hw
    (by norm_num) (by norm_num) (fun x => -x/2) 0 (by fun_prop)
    (by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hw hr0.le)) (by norm_num))
    (fun _ _ _ hU hu => (gaussianThreeWords F hp hi ht hU hu).2.1)
  have h3 := gaussCell F (J:=J12 F t.s) (l:=4/5) (u:=1) hs (by simp) hw
    (by norm_num) (by norm_num) (fun x => x/2) t.w (by fun_prop)
    (by
      intro r hr
      have he := div_le_div_of_nonneg_left hw (show (0:ℝ)<1/2 by norm_num)
        (show 1/2 ≤ r by linarith [hr.1])
      linarith only [he])
    (fun _ _ _ hU hu => (gaussianThreeWords F hp hi ht hU hu).2.2)
  rw [direct,ite_eq_right (show p.val≠2 by omega),ite_eq_left hp]
  linarith only [h1,h2,h3]

theorem gaussianThree (hp : p.val=3) (hi : i^2 = -1) (ht : Fits t 1 i) :
    net t ≤ 0 := by
  have hD : D t ≤ 0 := by
    unfold D
    split
    · exact gaussianThreeBack (prism p) hp hi ht
    · exact (gaussianThreeDirect (prism p) hp hi ht).trans
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.2.1) (by norm_num))
  have hflag : 0 ≤ flagHeight t.f := by
    rw [flagHeight,t.f.height]
    exact t.f.height_pos.le
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (hD.trans (mul_nonneg ht.2.1 hflag))) (Real.log_natCast_nonneg p.val)

end
end Global366
#print axioms Global366.gaussianThreeColumns
#print axioms Global366.gaussianThreeUnit
#print axioms Global366.gaussianThreeBack
#print axioms Global366.gaussianThreeWords
#print axioms Global366.gaussianThreeDirect
#print axioms Global366.gaussianThree
