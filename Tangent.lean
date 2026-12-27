import MixedBound

/-! A supporting line for the integral, with an arbitrary breakpoint
in the middle band. The endpoint constants are rational. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

open intervalIntegral Real
variable {c w r : ℝ}

private theorem bend (c w d a b l u : ℝ)
    (hl : 0 < l) (hlu : l ≤ u)
    (hb : ∀ x, d * G c x ≤ a + b*x) :
    (∫ t in l..u, d * G c (w/t)) ≤
      (u-l)*a + b*w*log (u/l) := by
  have hu := hl.trans_le hlu
  have hi : IntervalIntegrable (fun t => b*(w/t)) MeasureTheory.volume l u :=
    (continuousOn_const.mul (continuousRatio w hl hu)).intervalIntegrable
  have hj : IntervalIntegrable (fun t => d*G c (w/t)) MeasureTheory.volume l u :=
    (continuousOn_const.mul ((g_continuous c).comp_continuousOn
      (continuousRatio w hl hu))).intervalIntegrable
  refine le_trans (integral_mono_on hlu hj
    ((intervalIntegrable_const (c:=a)).add hi) (fun t _ => hb (w/t))) ?_
  rw [integral_add intervalIntegrable_const hi, integral_const,smul_eq_mul,integral_const_mul]
  simp only [div_eq_mul_inv w]
  rw [integral_const_mul,integral_inv_of_pos hl hu, mul_assoc b w]

def rateLog (r : ℝ) :=
  -log ((4/15)/(1/5))/2 - log (r/(4/15)) + log ((4/5)/r) + log (1/(4/5))/2

theorem tangent (c w : ℝ) (hl : 4/15 ≤ r) (hu : r ≤ 4/5) :
    bands (G c) (roof c) w ≤ (2*r-7/15)*c + rateLog r*w := by
  have hr : 0 < r := by linarith
  have left := bend c w 1 c (-1/2) (1/5) (4/15) (by norm_num) (by norm_num)
    (fun x => by rw [one_mul]; exact (min_le_right ..).trans (by linarith))
  have mid1 := bend c w 2 (2*c) (-1) (4/15) r (by norm_num) hl
    (fun x => by linarith only [show G c x ≤ c-x/2 from min_le_right ..])
  have mid2 := bend c w 2 0 1 r (4/5) hr hu
    (fun x => by linarith only [show G c x ≤ x/2 from min_le_left ..])
  have right := bend c w 1 0 (1/2) (4/5) 1 (by norm_num) (by norm_num)
    (fun x => by rw [one_mul]; exact (min_le_left ..).trans (by linarith))
  have cut := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    ((roof_continuous c).comp_continuousOn (continuousRatio w (by norm_num : (0:ℝ)<4/15) hr)).intervalIntegrable
    ((roof_continuous c).comp_continuousOn (continuousRatio w hr (by norm_num : (0:ℝ)<4/5))).intervalIntegrable
  simp only [one_mul] at left right
  simp only [Function.comp_apply] at cut
  rw [bands,← cut,rateLog]
  unfold roof
  linarith only [left,mid1,mid2,right]

/-- Combine the four logarithms before testing the supporting line. -/
theorem rateLog_eq (hr : 0 < r) :
    rateLog r = log (((1/(4/5:ℝ))/((4/15)/(1/5)))^2 *
      (((4/5)/r)/(r/(4/15)))^4)/4 := by
  conv_rhs =>
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_div (by positivity) (by positivity),log_div (by positivity : (4/5)/r ≠ 0) (by positivity)]
  rw [rateLog]
  push_cast
  ring

def rate (f : Flag) : ℝ :=
  if f.form = 1 then 0.41021 else if f.form = 3 then 0.19961 else 0.07243

theorem rate_pos (f : Flag) : 0 < rate f := by unfold rate; split_ifs <;> norm_num

theorem rate_tangent (f : Flag) (hs : flagHeight f < Bsource/2) :
    ∃ r : ℝ, 4/15 ≤ r ∧ r ≤ 4/5 ∧ 2*r-7/15 = rate f ∧ rateLog r ≤ flagHeight f := by
  let r := (rate f + 7/15)/2
  have hr : 4/15 ≤ r ∧ r ≤ 4/5 := by unfold r rate; split_ifs <;> norm_num
  refine ⟨r,hr.1,hr.2,by unfold r; ring,?_⟩
  rw [rateLog_eq (by linarith [hr.1]),flagHeight,f.height]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log
  · have : 0 < r := by linarith [hr.1]
    positivity
  · rcases shortFlag f hs with h|h|h <;> norm_num [r,rate,h]

theorem mixed_rate (f : Flag) (hs : flagHeight f < Bsource/2) (hw : 0 ≤ w) (c : ℝ) :
    bands (G c) (roof c) w - w*flagHeight f ≤ rate f*c := by
  obtain ⟨r,hl,hu,hr,hf⟩ := rate_tangent f hs
  have h := tangent c w hl hu
  rw [hr] at h
  linarith only [h,mul_le_mul_of_nonneg_right hf hw]

end
end Global366

#print axioms Global366.tangent
#print axioms Global366.mixed_rate
