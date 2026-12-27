import Absolute

/-! Regroup the three intervals in reciprocal frequency into orbits
at the binary and ternary places. Each later slot has a Jacobian
factor 1/pʲ. An extra amount t at slot one for p = 2 therefore
integrates to t/4 before normalization by 2/R. -/
namespace Global366
open Set intervalIntegral
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def bands (g h : ℝ → ℝ) (w : ℝ) : ℝ :=
  (∫ r in (1/5:ℝ)..4/15, g (w/r)) +
  (∫ r in (4/15:ℝ)..4/5, h (w/r)) +
  (∫ r in (4/5:ℝ)..1, g (w/r))

def B21 (p : ℝ) (g h : ℝ → ℝ) (w t r : ℝ) :=
  h (w/r) + (g (p*(w/r))+t)/p

def B22 (h : ℝ → ℝ) (w t r : ℝ) :=
  h (w/r) + (h (2*(w/r))+t)/2

def B121 (g h : ℝ → ℝ) (w t r : ℝ) :=
  g (w/r) + (h (2*(w/r))+t)/2 + g (4*(w/r))/4

def B2 (h : ℝ → ℝ) (w r : ℝ) := h (w/r)

def B12 (g h : ℝ → ℝ) (w r : ℝ) :=
  g (w/r) + h (3*(w/r))/3

def binaryBands (g h : ℝ → ℝ) (w t : ℝ) :=
  (∫ r in (1/2:ℝ)..8/15, B21 2 g h w t r) +
  (∫ r in (8/15:ℝ)..4/5, B22 h w t r) +
  (∫ r in (4/5:ℝ)..1, B121 g h w t r)

def ternaryBands (g h : ℝ → ℝ) (w : ℝ) :=
  (∫ r in (1/3:ℝ)..3/5, B2 h w r) +
  (∫ r in (3/5:ℝ)..4/5, B21 3 g h w 0 r) +
  (∫ r in (4/5:ℝ)..1, B12 g h w r)

variable {g h : ℝ → ℝ} {a b c : ℝ}

theorem continuousRatio (w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun r => w/r) [[a,b]] :=
  continuousOn_const.div continuousOn_id
    (fun _ hr => ne_of_mem_of_not_mem hr (notMem_uIcc_of_lt ha hb))

theorem B21_cont (hg : Continuous g) (hh : Continuous h) (p w t : ℝ)
    (ha : 0 < a) (hb : 0 < b) : ContinuousOn (B21 p g h w t) [[a,b]] := by
  have h0 := continuousRatio w ha hb
  exact (hh.comp_continuousOn h0).add
    (((hg.comp_continuousOn (continuousOn_const.mul h0)).add continuousOn_const).div_const p)

theorem B22_cont (hh : Continuous h) (w t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (B22 h w t) [[a,b]] := B21_cont hh hh 2 w t ha hb

theorem B121_cont (hg : Continuous g) (hh : Continuous h) (w t : ℝ)
    (ha : 0 < a) (hb : 0 < b) : ContinuousOn (B121 g h w t) [[a,b]] :=
  (B21_cont hh hg 2 w t ha hb).add
    ((hg.comp_continuousOn (continuousOn_const.mul (continuousRatio w ha hb))).div_const 4)

theorem B2_cont (hh : Continuous h) (w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (B2 h w) [[a,b]] := hh.comp_continuousOn (continuousRatio w ha hb)

theorem B12_cont (hg : Continuous g) (hh : Continuous h) (w : ℝ)
    (ha : 0 < a) (hb : 0 < b) : ContinuousOn (B12 g h w) [[a,b]] := by
  rw [show B12 g h w = B21 3 h g w 0 by funext r; simp only [B12,B21,add_zero] ]
  exact B21_cont hh hg 3 w 0 ha hb

/-- Integral on one later slot, after substituting its own reciprocal
frequency r/p. -/
theorem slot_integral (g : ℝ → ℝ) (w p a b : ℝ) :
    (∫ r in a..b, g (p*(w/r))/p) = ∫ r in a/p..b/p, g (w/r) := by
  rw [integral_div,div_eq_inv_mul,← smul_eq_mul]
  have eq : (fun r : ℝ => g (p*(w/r))) = fun r => g (w/(r/p)) := by
    funext r
    rw [div_div_eq_mul_div,mul_comm w p,mul_div_assoc]
  rw [eq]
  exact inv_smul_integral_comp_div (fun r => g (w/r)) p

theorem pair_integral (hg : Continuous g) (hh : Continuous h) (p w t : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ r in a..b, B21 p g h w t r) =
      (∫ r in a..b, h (w/r)) + (∫ r in a/p..b/p, g (w/r)) + (b-a)*t/p := by
  have h0 := continuousRatio w ha hb
  have hg' : IntervalIntegrable (fun r => g (p*(w/r))) MeasureTheory.volume a b :=
    (hg.comp_continuousOn (continuousOn_const.mul h0)).intervalIntegrable
  have ht : IntervalIntegrable (fun _ => t) MeasureTheory.volume a b := intervalIntegrable_const
  have hh' : IntervalIntegrable (fun r => h (w/r)) MeasureTheory.volume a b :=
    (hh.comp_continuousOn h0).intervalIntegrable
  unfold B21
  rw [integral_add hh' ((hg'.add ht).div_const p),
    integral_div,integral_add hg' ht,integral_const,smul_eq_mul,add_div,
    ← integral_div,slot_integral,add_assoc]

private theorem join_adjacent (hg : Continuous g) (w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ r in a..b, g (w/r)) + (∫ r in b..c, g (w/r)) = ∫ r in a..c, g (w/r) :=
  integral_add_adjacent_intervals (hg.comp_continuousOn (continuousRatio w ha hb)).intervalIntegrable
    (hg.comp_continuousOn (continuousRatio w hb hc)).intervalIntegrable

theorem binaryBands_eq (hg : Continuous g) (hh : Continuous h) (w t : ℝ) :
    binaryBands g h w t = bands g h w + t/4 := by
  have i21 := pair_integral hg hh 2 w t (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<8/15 by norm_num)
  have i22 := pair_integral hh hh 2 w t (show (0:ℝ)<8/15 by norm_num)
    (show (0:ℝ)<4/5 by norm_num)
  have i121 := pair_integral hh hg 2 w t (show (0:ℝ)<4/5 by norm_num)
    (show (0:ℝ)<1 by norm_num)
  have k : IntervalIntegrable (fun r => g (4*(w/r))/4) MeasureTheory.volume (4/5:ℝ) 1 :=
    ((hg.comp_continuousOn (continuousOn_const.mul
      (continuousRatio w (by norm_num) (by norm_num)))).div_const 4).intervalIntegrable
  have j := integral_add (B21_cont hh hg 2 w t (by norm_num) (by norm_num)).intervalIntegrable k
  rw [i121,slot_integral] at j
  have hg1 := join_adjacent hg w (show (0:ℝ)<1/5 by norm_num)
    (show (0:ℝ)<1/4 by norm_num) (show (0:ℝ)<4/15 by norm_num)
  have hh1 := join_adjacent hh w (show (0:ℝ)<4/15 by norm_num)
    (show (0:ℝ)<2/5 by norm_num) (show (0:ℝ)<1/2 by norm_num)
  have hh2 := join_adjacent hh w (show (0:ℝ)<4/15 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<8/15 by norm_num)
  have hh3 := join_adjacent hh w (show (0:ℝ)<4/15 by norm_num)
    (show (0:ℝ)<8/15 by norm_num) (show (0:ℝ)<4/5 by norm_num)
  unfold binaryBands bands
  change (∫ r in (1/2:ℝ)..8/15, B21 2 g h w t r) +
      (∫ r in (8/15:ℝ)..4/5, B21 2 h h w t r) +
      (∫ r in (4/5:ℝ)..1, B21 2 h g w t r + g (4*(w/r))/4) = _
  rw [i21,i22,j]
  norm_num
  linarith only [hg1,hh1,hh2,hh3]

theorem ternaryBands_eq (hg : Continuous g) (hh : Continuous h) (w : ℝ) :
    ternaryBands g h w = bands g h w := by
  have i21 := pair_integral hg hh 3 w 0 (show (0:ℝ)<3/5 by norm_num)
    (show (0:ℝ)<4/5 by norm_num)
  have i12 := pair_integral hh hg 3 w 0 (show (0:ℝ)<4/5 by norm_num)
    (show (0:ℝ)<1 by norm_num)
  have hh1 := join_adjacent hh w (show (0:ℝ)<4/15 by norm_num)
    (show (0:ℝ)<1/3 by norm_num) (show (0:ℝ)<3/5 by norm_num)
  have hh2 := join_adjacent hh w (show (0:ℝ)<4/15 by norm_num)
    (show (0:ℝ)<3/5 by norm_num) (show (0:ℝ)<4/5 by norm_num)
  have e : B12 g h w = B21 3 h g w 0 := by funext r; simp only [B12,B21,add_zero]
  unfold ternaryBands bands B2
  rw [e,i21,i12]
  norm_num
  linarith only [hh1,hh2]

end
end Global366
#print axioms Global366.binaryBands_eq
#print axioms Global366.ternaryBands_eq
