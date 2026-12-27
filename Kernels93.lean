import Integrals93

/- Kernel identities in reciprocal frequency, including touching intervals.
   The contact of two intervals is their overlap under dilation of r. -/
namespace Spectral93
open Real Set intervalIntegral MeasureTheory
open scoped Interval
noncomputable section

theorem cross_integral {x y a b : ℝ} (hxy : x ≤ y) (hya : y ≤ a)
    (hab : a ≤ b) (n m : ℝ) :
    -(n*m)/2 * (∫ t in a..b, ∫ r in x..y, (t-r)⁻¹) = cross x y n a b m := by
  have he : (∫ t in a..b, ∫ r in x..y, (t-r)⁻¹) =
      ∫ t in a..b, log (t-x) - log (t-y) := by
    apply integral_congr_ae_restrict
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hy := sub_pos.mpr (hya.trans_lt ht.1)
    have hx := sub_pos.mpr (hxy.trans_lt (hya.trans_lt ht.1))
    rw [integral_comp_sub_left (fun r : ℝ => r⁻¹) t,integral_inv_of_pos hy hx,log_div hx.ne' hy.ne']
  have hi (s : ℝ) : IntervalIntegrable (fun t => log (t-s)) volume a b := by
    simpa only [sub_add_cancel] using
      (intervalIntegrable_log' (a:=a-s) (b:=b-s)).comp_sub_right s
  rw [he,integral_sub (hi x) (hi y),integral_comp_sub_right log x,
    integral_comp_sub_right log y,integral_log,integral_log]
  unfold cross F
  ring

theorem reflection_integral {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hab : a ≤ b) (n m : ℝ) :
    n*m/4 * (∫ t in a..b, ∫ r in x..y, (r+t)⁻¹) = reflection x y n a b m := by
  have he : (∫ t in a..b, ∫ r in x..y, (r+t)⁻¹) =
      ∫ t in a..b, log (t+y) - log (t+x) := by
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht' := ha.trans_le ht.1
    dsimp only
    rw [integral_comp_add_right (fun r : ℝ => r⁻¹) t,
      integral_inv_of_pos (add_pos hx ht') (add_pos hy ht'),
      log_div (by positivity) (by positivity),add_comm y t,add_comm x t]
  have hi (s : ℝ) : IntervalIntegrable (fun t => log (t+s)) volume a b := by
    simpa only [add_sub_cancel_right] using
      (intervalIntegrable_log' (a:=a+s) (b:=b+s)).comp_add_right s
  rw [he,integral_sub (hi y) (hi x),integral_comp_add_right log y,
    integral_comp_add_right log x,integral_log,integral_log]
  unfold reflection F
  simp only [add_comm b,add_comm a]
  ring

def entropy (t : ℝ) := (t*log t-(t-1)*log (t-1))/(t-1)

theorem diagonal_eq {x y : ℝ} (hx : 0 < x) (hxy : x < y) (n : ℝ) :
    n^2/2 * (y-x) * (entropy (y/x) - (eulerMascheroniConstant + log (2*π))) =
    diagonal x y n := by
  have hy := hx.trans hxy
  have h := sub_pos.mpr hxy
  unfold entropy diagonal F
  rw [show y/x-1=(y-x)/x by field_simp,log_div hy.ne' hx.ne',log_div h.ne' hx.ne']
  field_simp
  ring

theorem mass_R : ((4/15-1/5)+2*(4/5-4/15)+(1-4/5):ℝ) = 4/3 := by norm_num

theorem mass_B :
    (∫ r in (1/5:ℝ)..4/15, r⁻¹) + 2*(∫ r in (4/15:ℝ)..4/5, r⁻¹) +
    (∫ r in (4/5:ℝ)..1, r⁻¹) = log 15 := by
  rw [integral_inv_of_pos (by norm_num) (by norm_num),
    integral_inv_of_pos (by norm_num) (by norm_num),
    integral_inv_of_pos (by norm_num) (by norm_num),
    ← log_rpow (by norm_num : (0:ℝ) < 4/5/(4/15)),
    ← log_mul (by norm_num) (by positivity),← log_mul (by positivity) (by norm_num)]
  norm_num

def overlap (q x y a b : ℝ) := max 0 (min y (b/q) - max x (a/q))
def dilation (q : ℝ) : ℝ :=
  1 * overlap q (3/15) (4/15) (3/15) (4/15) +
  2 * overlap q (3/15) (4/15) (4/15) (12/15) +
  1 * overlap q (3/15) (4/15) (12/15) (15/15) +
  2 * overlap q (4/15) (12/15) (3/15) (4/15) +
  4 * overlap q (4/15) (12/15) (4/15) (12/15) +
  2 * overlap q (4/15) (12/15) (12/15) (15/15) +
  1 * overlap q (12/15) (15/15) (3/15) (4/15) +
  2 * overlap q (12/15) (15/15) (4/15) (12/15) +
  1 * overlap q (12/15) (15/15) (12/15) (15/15)

theorem dilation_tail {q : ℝ} (hq : 5 ≤ q) : dilation q = 0 := by
  have aux (x y a b : ℝ) (hx : 1/5 ≤ x) (hb : b ≤ 1) : overlap q x y a b = 0 := by
    have h : b/q ≤ x := (div_le_iff₀ (by linarith : 0 < q)).mpr (by nlinarith)
    exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (h.trans (le_max_left _ _))))
  unfold dilation
  repeat' rw [aux _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

theorem dilation_small : dilation 2 = 13/15 ∧ dilation 3 = 4/15 ∧ dilation 4 = 1/20 := by
  norm_num [dilation,overlap,min_def,max_def]

theorem scalar_contact :
    (dilation 2 + dilation 4)*log 2 + dilation 3*log 3 =
       11/12*log 2 + 4/15*log 3 := by
  rw [dilation_small.1,dilation_small.2.1,dilation_small.2.2]
  ring

end
end Spectral93
