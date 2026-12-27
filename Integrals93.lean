import Q93
import Constants93
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Integrate the isolated bounds with respect to reciprocal frequency.
   Endpoints where a piece is empty require separate attention. -/
namespace Spectral93
noncomputable section
open Real Set intervalIntegral
open scoped Interval

def layerTwo (c d w r : ℝ) : ℝ := min (w/r) (min d (2*c-w/r))
def layerOne (c w r : ℝ) : ℝ := min (w/r/2) (c-w/r/2)

private theorem inside {x y v : ℝ} (hxy : x ≤ y) :
    x ≤ clip x y v ∧ clip x y v ≤ y :=
  ⟨le_max_left _ _,max_le hxy (min_le_left _ _)⟩

private theorem shifted_left {x y v : ℝ} (h : x < clip x y v) :
    clip x y v ≤ v := by
  unfold clip at *
  exact max_le (lt_of_lt_of_le ((lt_max_iff.mp h).resolve_left (lt_irrefl _)) (min_le_right _ _)).le (min_le_right _ _)

private theorem shifted_right {x y v : ℝ} (h : clip x y v < y) :
    v ≤ clip x y v := by
  unfold clip at *
  have h' := (max_lt_iff.mp h).2
  have hv : v < y := by simpa using (min_lt_iff.mp h')
  rw [min_eq_right hv.le]
  exact le_max_right _ _

private theorem contDiv {a b : ℝ} (w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x => w / x) [[a,b]] :=
  continuousOn_const.div continuousOn_id (fun _ hx => ne_of_mem_of_not_mem hx (notMem_uIcc_of_lt ha hb))

private theorem intDiv {a b : ℝ} (w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ r in a..b, w / r) = w * log (b/a) := by
  simp only [div_eq_mul_inv]
  rw [integral_const_mul,integral_inv_of_pos ha hb,div_eq_mul_inv]

set_option maxHeartbeats 900000 in
theorem two_integral {x y c d w : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hd : 0 < d) (hdc : d ≤ c) (hw : 0 < w) :
    (∫ r in x..y, layerTwo c d w r) = two x y c d w := by
  let u := clip x y (w/(2*c-d))
  let v := clip x y (w/d)
  have hu : x ≤ u := (inside hxy).1
  have hv : v ≤ y := (inside hxy).2
  have he : d ≤ 2*c-d := by linarith
  have hh : 0 < 2*c-d := hd.trans_le he
  have huv : u ≤ v := max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_left hw.le hd he))
  have up := hx.trans_le hu
  have vp := up.trans_le huv
  have hy := vp.trans_le hv
  have ig {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      IntervalIntegrable (layerTwo c d w) MeasureTheory.volume a b := by
    have hc := contDiv w ha hb
    exact (hc.inf (continuousOn_const.inf (continuousOn_const.sub hc))).intervalIntegrable
  have left : (∫ r in x..u, layerTwo c d w r) =
      (∫ r in x..u, 2*c - w/r) := by
    rcases hu.eq_or_lt with h|h
    · rw [h,integral_same,integral_same]
    apply integral_congr
    intro r hr
    rw [uIcc_of_le hu] at hr
    have hrp := hx.trans_le hr.1
    have ht : 2*c-d ≤ w/r :=
      (le_div_iff₀ hrp).mpr (by rw [mul_comm]; exact (le_div_iff₀ hh).mp (hr.2.trans (shifted_left h)))
    unfold layerTwo
    rw [min_eq_right (show 2*c-w/r ≤ d by linarith),min_eq_right (by linarith)]
  have mid : (∫ r in u..v, layerTwo c d w r) = (∫ _r in u..v, d) := by
    rcases huv.eq_or_lt with h|h
    · rw [h,integral_same,integral_same]
    apply integral_congr
    intro r hr
    rw [uIcc_of_le huv] at hr
    have hrp := up.trans_le hr.1
    have ht : w/r ≤ 2*c-d :=
      (div_le_iff₀ hrp).mpr (by rw [mul_comm]; exact (div_le_iff₀ hh).mp ((shifted_right (h.trans_le hv)).trans hr.1))
    have hs : d ≤ w/r :=
      (le_div_iff₀ hrp).mpr (by rw [mul_comm]; exact (le_div_iff₀ hd).mp (hr.2.trans (shifted_left (hu.trans_lt h))))
    unfold layerTwo
    rw [min_eq_left (show d ≤ 2*c-w/r by linarith),min_eq_right hs]
  have right : (∫ r in v..y, layerTwo c d w r) = (∫ r in v..y, w/r) := by
    rcases hv.eq_or_lt with h|h
    · rw [h,integral_same,integral_same]
    apply integral_congr
    intro r hr
    rw [uIcc_of_le hv] at hr
    have hrp := vp.trans_le hr.1
    have ht : w/r ≤ d :=
      (div_le_iff₀ hrp).mpr (by rw [mul_comm]; exact (div_le_iff₀ hd).mp ((shifted_right h).trans hr.1))
    unfold layerTwo
    rw [min_eq_left (le_min ht (by linarith))]
  rw [← integral_add_adjacent_intervals (ig hx vp) (ig vp hy),
      ← integral_add_adjacent_intervals (ig hx up) (ig up vp),left,mid,right,
      integral_sub intervalIntegrable_const (contDiv w hx up).intervalIntegrable,
      integral_const,integral_const,smul_eq_mul,smul_eq_mul,intDiv w hx up,intDiv w vp hy]
  change _ = 2*c*(u-x)+d*(v-u)+w*log (x*y/(u*v))
  rw [log_div up.ne' hx.ne',log_div hy.ne' vp.ne',
    log_div (by positivity) (by positivity),log_mul hx.ne' hy.ne',log_mul up.ne' vp.ne']
  ring

theorem one_integral {x y c w : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hc : 0 < c) (hw : 0 < w) :
    (∫ r in x..y, layerOne c w r) = one x y c w := by
  have he : layerOne c w = fun r => (1/2:ℝ) * layerTwo c c w r := by
    funext r
    unfold layerOne layerTwo
    by_cases h : w/r ≤ c
    · rw [min_eq_left (show w/r/2 ≤ c-w/r/2 by linarith),
          min_eq_left (show c ≤ 2*c-w/r by linarith),min_eq_left h]
      ring
    · rw [min_eq_right (show c-w/r/2 ≤ w/r/2 by linarith),
          min_eq_right (show 2*c-w/r ≤ c by linarith),min_eq_right (by linarith)]
      ring
  rw [he,integral_const_mul,two_integral hx hxy hc le_rfl hw]
  unfold two one
  rw [show 2*c-c=c by ring]
  dsimp
  simp only [sq]
  ring

def integrated (c d w f : ℝ) :=
  2/(4/3)*((∫ r in (1/5:ℝ)..4/15, layerOne c w r)
    + (∫ r in (4/15:ℝ)..4/5, layerTwo c d w r)
    + (∫ r in (4/5:ℝ)..1, layerOne c w r) - w*log f/4)

theorem integrated_eq {c d w : ℝ} (hd : 0 < d) (hdc : d ≤ c) (hw : 0 < w) (f : ℝ) :
    integrated c d w f = Q c d w f := by
  have hc := hd.trans_le hdc
  unfold integrated Q
  rw [one_integral (by norm_num) (by norm_num) hc hw,
    two_integral (by norm_num) (by norm_num) hd hdc hw,
    one_integral (by norm_num) (by norm_num) hc hw]
end
end Spectral93
