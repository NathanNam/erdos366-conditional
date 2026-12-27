import GridWeight

/-! Shift between any two nonnegative real weights. At each slot an
    actual column transports by the absolute difference in depth.
    The two shifts need not be simultaneously realizable. We first
    vary one frequency, then the other, using continuity twice. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {w z l u : ℝ}

private theorem grid_cell (hs : VBound p.val s 0) (hw : 0 ≤ w) (hz : 0 ≤ z)
    {J : F.A → ℝ → Prop} {g : ℝ → ℝ}
    (hj : J ∈ [J1 F s, J2 F s, J21 F s, J22 F s, J12 F s, J121 F s])
    (hl : 0 < l) (hlu : l < u) (hg : ContinuousOn g (Set.uIcc l u))
    (m : ℝ) (eq : ∀ r, g r = m * (|w-z|/r/2))
    (move : ∀ {U V : F.A} {d}, Rescale F s U V d →
      ∀ {a}, J U a → J V (a+m*d)) :
    cell F J w l u ≤ cell F J z l u + ∫ r in l..u, g r := by
  obtain ⟨W,hW⟩ := cells F s hs J hj w l u hl hlu hw
  obtain ⟨Z,hZ⟩ := cells F s hs J hj z l u hl hlu hz
  rw [cell_equal F J hl hlu hw hW,cell_equal F J hl hlu hz hZ,← sub_le_iff_le_add]
  rw [Set.uIcc_of_le hlu.le] at hg
  rw [← integral_sub (hW.1.intervalIntegrable_of_Icc hlu.le)
    (hg.intervalIntegrable_of_Icc hlu.le)]
  apply pivot_integral F hl hlu hz (hW.1.sub hg) hZ
  intro r hr U ht hu a ha
  have shift (q : ℝ) (hq : q ∈ Set.Icc l u) (V : F.A) (ht' : V ∈ F.T)
      (hv : VExact p.val (F.atShift 0 V) (w/q/2)) :
      W q - m * (|z/r-w/q|/2) ≤ a := by
    apply sub_le_iff_le_add.mpr
    exact (hW.2 q hq V ht' hv).1 (move (rescale_exists F s ht ht' hu hv).some ha)
  have cont : ContinuousOn (fun q => w/q) (Set.Icc l u) :=
    continuousOn_const.div continuousOn_id (fun q hq => (hl.trans_le hq.1).ne')
  have cv : ContinuousOn (fun q => W q - m * (|z/r-w/q|/2)) (Set.Icc l u) :=
    hW.1.sub (continuousOn_const.mul ((continuousOn_const.sub cont).abs.div_const _))
  change W r - g r ≤ a
  rw [eq,show |w-z|/r = |z/r-w/r| by
    rw [← sub_div,abs_div,abs_of_pos (hl.trans_le hr.1),abs_sub_comm]]
  by_contra! hbad
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp (cv r hr) _ (sub_pos.mpr hbad)
  obtain ⟨q,hq,hd,V,ht',hv⟩ := realizable_near F hl hlu hw hr hδ
  have hq' := hclose hq hd
  rw [Real.dist_eq,abs_lt] at hq'
  linarith only [hq'.1,shift q hq V ht' hv]

private theorem grouped {a b c d e f g h i : ℝ}
    (ha : a ≤ d+g) (hb : b ≤ e+h) (hc : c ≤ f+i) :
    a+b+c ≤ d+e+f+(g+h+i) := by linarith

theorem gridSlope (hs : VBound p.val s 0) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    direct F s w ≤ direct F s z + |w-z| *Bsource/2 := by
  have hg := simple_cont 0 1
  have hh := double_cont 0 1
  have eq : bands (simpleLine 0 1) (doubleLine 0 1) |w-z| = |w-z| *Bsource/2 := by
    simpa using line_integral 0 1 |w-z|
  rw [← eq]
  unfold direct
  split_ifs
  · have eb := binaryBands_eq hg hh |w-z| 0
    rw [zero_div,add_zero] at eb
    rw [← eb]
    unfold binaryBands
    refine grouped ?_ ?_ ?_
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) 3 ?_ (fun {_ _ _} M {_} h => M.move21 h)
      intro r
      unfold B21 simpleLine doubleLine
      ring
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (B22_cont hh _ _ (by norm_num) (by norm_num)) 4 ?_ (fun {_ _ _} M {_} h => M.move22 h)
      intro r
      unfold B22 doubleLine
      ring
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (B121_cont hg hh _ _ (by norm_num) (by norm_num)) 4 ?_ (fun {_ _ _} M {_} h => M.move121 h)
      intro r
      unfold B121 simpleLine doubleLine
      ring
  · rw [← ternaryBands_eq hg hh |w-z|]
    unfold ternaryBands
    refine grouped ?_ ?_ ?_
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (B2_cont hh _ (by norm_num) (by norm_num)) 2 ?_ (fun {_ _ _} M {_} h => M.move2 h)
      intro r
      unfold B2 doubleLine
      ring
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) 3 ?_ (fun {_ _ _} M {_} h => M.move21 h)
      intro r
      unfold B21 simpleLine doubleLine
      ring
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (B12_cont hg hh _ (by norm_num) (by norm_num)) 3 ?_ (fun {_ _ _} M {_} h => M.move12 h)
      intro r
      unfold B12 simpleLine doubleLine
      ring
  · unfold bands
    refine grouped ?_ ?_ ?_
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (hg.comp_continuousOn (continuousRatio |w-z| (by norm_num) (by norm_num))) 1 ?_ ?_
      · intro r
        simp [simpleLine]
      · intro U V d M a ha
        rw [one_mul]
        exact M.move1 ha
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (hh.comp_continuousOn (continuousRatio |w-z| (by norm_num) (by norm_num))) 2 ?_
          (fun {_ _ _} M {_} h => M.move2 h)
      intro r
      unfold doubleLine
      ring
    · refine grid_cell F hs hw hz (by simp) (by norm_num) (by norm_num)
        (hg.comp_continuousOn (continuousRatio |w-z| (by norm_num) (by norm_num))) 1 ?_ ?_
      · intro r
        simp [simpleLine]
      · intro U V d M a ha
        rw [one_mul]
        exact M.move1 ha

theorem grid_abs (hs : VBound p.val s 0) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    |direct F s w - direct F s z| ≤ |w-z| *Real.log 15/2 := by
  have hf := gridSlope F hs hw hz
  have hb := gridSlope F hs hz hw
  rw [abs_sub_comm z w] at hb
  rw [← Bsource_eq,abs_le]
  constructor <;> linarith only [hf,hb]

end
end Global366
#print axioms Global366.gridSlope
#print axioms Global366.grid_abs
