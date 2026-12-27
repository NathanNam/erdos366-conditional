import Bridge366

/- Upper bounds from actual realizable columns, transferred through
the continuous extension and integrated with respect to dr. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

open intervalIntegral
variable (F : Fontaine p) (s : ℂ_[p]) {l u w : ℝ}

theorem cell_upper (J : F.A → ℝ → Prop)
    (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s, J2 F s, J21 F s, J22 F s, J12 F s, J121 F s])
    (g : ℝ → ℝ) (k : ℝ) (hl : 0<l) (hlu : l<u) (hw : 0≤w)
    (hg : ContinuousOn g (Set.uIcc l u))
    (test : ∀ r ∈ Set.Icc l u, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
      J U (g r + k)) :
    cell F J w l u ≤ (∫ r in l..u, g r) + (u-l)*k := by
  obtain ⟨L,hL⟩ := cells F s hs J hj w l u hl hlu hw
  rw [cell_equal F J hl hlu hw hL]
  have hk : IntervalIntegrable (fun _ => k) MeasureTheory.volume l u := intervalIntegrable_const
  have add := integral_add hg.intervalIntegrable hk
  rw [integral_const,smul_eq_mul] at add
  rw [← add]
  rw [Set.uIcc_of_le hlu.le] at hg
  apply integral_mono_on hlu.le (hL.1.intervalIntegrable_of_Icc hlu.le)
    ((hg.add continuousOn_const).intervalIntegrable_of_Icc hlu.le)
  intro x hx
  by_contra! h
  have ha := hL.1.sub (hg.add (continuousOn_const (c:=k)))
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousWithinAt_iff.mp (ha x hx) _ (sub_pos.mpr h)
  obtain ⟨r,hr,hd,U,ht,hu⟩ := realizable_near F hl hlu hw hx hδ
  have hle : L r ≤ g r + k := (hL.2 r hr U ht hu).1 (test r hr U ht hu)
  have he := hm hr hd
  simp only [Real.dist_eq,Pi.sub_apply,Pi.add_apply,abs_lt] at he
  linarith

def simpleLine (c a x : ℝ) := c+a*x/2
def doubleLine (c a x : ℝ) := 2*c+a*x

theorem simple_cont (c a : ℝ) : Continuous (simpleLine c a) := by unfold simpleLine; fun_prop
theorem double_cont (c a : ℝ) : Continuous (doubleLine c a) := by unfold doubleLine; fun_prop

private theorem int_linear (c a w : ℝ) (hl : 0<l) (hu : 0<u) :
    (∫ r in l..u, c+a*(w/r)) = (u-l)*c + (a*w)*(∫ r in l..u, r⁻¹) := by
  have hi : IntervalIntegrable (fun r => a*(w/r)) MeasureTheory.volume l u :=
    (continuousOn_const.mul (continuousRatio w hl hu)).intervalIntegrable
  rw [integral_add (intervalIntegrable_const (c:=c)) hi,
    integral_const,smul_eq_mul,integral_const_mul]
  simp only [div_eq_mul_inv]
  rw [integral_const_mul,mul_assoc a w]

theorem line_integral (c a w : ℝ) :
    bands (simpleLine c a) (doubleLine c a) w =
      mass*c + a*w*Bsource/2 := by
  have eq (r : ℝ) : simpleLine c a (w/r) = c+(a/2)*(w/r) := by unfold simpleLine; ring
  unfold bands
  simp_rw [eq,doubleLine]
  rw [int_linear _ _ _ (by norm_num) (by norm_num),int_linear _ _ _ (by norm_num) (by norm_num),
    int_linear _ _ _ (by norm_num) (by norm_num)]
  unfold mass Bsource
  ring

def overlapUnits (p : Nat.Primes) :=
  Spectral93.dilation p.val + Spectral93.dilation ((p.val:ℝ)^2)

theorem overlap2 (hp : p.val = 2) : overlapUnits p = 11/12 := by
  norm_num [overlapUnits,hp, Spectral93.dilation_small.1,Spectral93.dilation_small.2.2]

theorem overlap3 (hp : p.val = 3) : overlapUnits p = 4/15 := by
  unfold overlapUnits
  rw [hp,Nat.cast_ofNat, Spectral93.dilation_small.2.1,Spectral93.dilation_tail (by norm_num)]
  ring

theorem overlap5 (hp : 5 ≤ p.val) : overlapUnits p = 0 := by
  have h : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  rw [overlapUnits,Spectral93.dilation_tail h,Spectral93.dilation_tail (by nlinarith)]
  ring

end
end Global366
#print axioms Global366.cell_upper
#print axioms Global366.line_integral
