import ShiftCeiling

/-! Return the shifted columns to weight zero. The minimum at zero
minus the cost of the return trip bounds each realizable output from
below. The continuous lower bound passes through the cell integral. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {w l u : ℝ}

private theorem return_cell (hs : VBound p.val s 0) (hw : 0 ≤ w)
    {J : F.A → ℝ → Prop} {g : ℝ → ℝ}
    (hj : J ∈ [J1 F s, J2 F s, J21 F s, J22 F s, J12 F s, J121 F s])
    (hl : 0 < l) (hlu : l < u) (hg : ContinuousOn g (Set.uIcc l u))
    (move : ∀ r : ℝ, ∀ {U V : F.A}, Rescale F s U V (w/r/2) →
      ∀ {z}, J U z → J V (z+g r)) :
    cell F J 0 l u ≤ cell F J w l u + ∫ r in l..u, g r := by
  have hmin := minimum_curve F s hs hj (w:=0) le_rfl hl hlu
  have hc : ContinuousOn (curve F J 0 l u) (Set.uIcc l u) := by
    rw [Set.uIcc_of_le hlu.le]
    exact hmin.1
  have zero : LiftShift93.Realizable F 0 0 := by
    simpa only [Rat.cast_zero] using LiftShift93.rational F 0 0 le_rfl
  obtain ⟨U,ht,hu⟩ := zero
  apply sub_le_iff_le_add.mp
  unfold cell
  rw [← integral_sub hc.intervalIntegrable hg.intervalIntegrable]
  refine cell_lower F J (cells F s hs) hj hl hlu hw (g:=fun r => curve F J 0 l u r - g r)
    (hc.sub hg) ?_
  intro r hr V hv hV z hz
  have h₀ := (hmin.2 r hr U ht (by rw [zero_div]; exact hu)).2
  have hm := rescale_exists F s hv ht hV hu
  rw [sub_zero,abs_of_nonneg (div_nonneg hw (hl.le.trans hr.1))] at hm
  exact sub_le_iff_le_add.mpr (h₀ (move r hm.some hz))

private theorem three_returned {a b c d e f g h i : ℝ}
    (ha : a ≤ d+g) (hb : b ≤ e+h) (hc : c ≤ f+i) :
    a+b+c ≤ d+e+f+(g+h+i) := by linarith

theorem lowerSlope (hs : VBound p.val s 0) (hw : 0 ≤ w) :
    direct F s 0 ≤ direct F s w + w*Bsource/2 := by
  have hg := simple_cont 0 1
  have hh := double_cont 0 1
  have eq : bands (simpleLine 0 1) (doubleLine 0 1) w = w*Bsource/2 := by
    simpa using line_integral 0 1 w
  rw [← eq]
  unfold direct
  split_ifs
  · have eb := binaryBands_eq hg hh w 0
    rw [zero_div,add_zero] at eb
    rw [← eb]
    unfold binaryBands
    refine three_returned ?_ ?_ ?_
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) ?_
      intro r U V M z hz
      convert M.move21 hz using 1
      unfold B21 simpleLine doubleLine
      ring
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (B22_cont hh _ _ (by norm_num) (by norm_num)) ?_
      intro r U V M z hz
      convert M.move22 hz using 1
      unfold B22 doubleLine
      ring
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (B121_cont hg hh _ _ (by norm_num) (by norm_num)) ?_
      intro r U V M z hz
      convert M.move121 hz using 1
      unfold B121 simpleLine doubleLine
      ring
  · rw [← ternaryBands_eq hg hh w]
    unfold ternaryBands
    refine three_returned ?_ ?_ ?_
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (B2_cont hh _ (by norm_num) (by norm_num)) ?_
      intro r U V M z hz
      convert M.move2 hz using 1
      unfold B2 doubleLine
      ring
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) ?_
      intro r U V M z hz
      convert M.move21 hz using 1
      unfold B21 simpleLine doubleLine
      ring
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (B12_cont hg hh _ (by norm_num) (by norm_num)) ?_
      intro r U V M z hz
      convert M.move12 hz using 1
      unfold B12 simpleLine doubleLine
      ring
  · unfold bands
    refine three_returned ?_ ?_ ?_
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (hg.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) ?_
      intro r U V M z hz
      simpa [simpleLine] using M.move1 hz
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (hh.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) ?_
      intro r U V M z hz
      convert M.move2 hz using 1
      unfold doubleLine
      ring
    · refine return_cell F hs hw (by simp) (by norm_num) (by norm_num)
        (hg.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) ?_
      intro r U V M z hz
      simpa [simpleLine] using M.move1 hz

theorem absSlope (hs : VBound p.val s 0) (hw : 0 ≤ w) :
    |direct F s w - direct F s 0| ≤ w*Bsource/2 := by
  rw [abs_le]
  constructor <;> linarith only [lowerSlope F hs hw,directSlope F hs hw]

end
end Global366
#print axioms Global366.lowerSlope
#print axioms Global366.absSlope
