import Bridge366

/-! The same extended price on the nonnegative half-line computes
    the cell at every nonnegative weight. Thus a uniform estimate
    on w/r proves continuity even at the boundary w=0. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} (F : Fontaine p) {J : F.A → ℝ → Prop} {a b : ℝ}

theorem cell_weight_bound (ha : 0 < a) (hab : a < b)
    (hb : PivotBounds F J) (hs : CanShift F J)
    {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    |cell F J w a b - cell F J z a b| ≤ (4/a*|b-a|)*|w-z| := by
  obtain ⟨H,hH,glb⟩ := extend_prices F hb (joint_lip F hb hs)
  have rep (u : ℝ) (hu : 0 ≤ u) : cell F J u a b = ∫ r in a..b, H (u/r) := by
    have hr : ContinuousOn (fun r => u/r) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
    exact cell_equal F J ha hab hu (L:=fun r => H (u/r))
      ⟨hH.continuous.comp_continuousOn hr,fun r h => glb _ (div_nonneg hu (ha.le.trans h.1))⟩
  have integrable (u : ℝ) : IntervalIntegrable (fun r => H (u/r)) MeasureTheory.volume a b :=
    (hH.continuous.comp_continuousOn (continuousRatio u ha (ha.trans hab))).intervalIntegrable
  rw [rep w hw,rep z hz,← integral_sub (integrable w) (integrable z),← Real.norm_eq_abs,
    show 4/a*|b-a| * |w-z| = 4*(|w-z|/a)*|b-a| by ring]
  apply norm_integral_le_of_norm_le_const
  intro r hr
  rw [Set.uIoc_of_le hab.le] at hr
  have h := hH.dist_le_mul (w/r) (z/r)
  rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (ha.trans hr.1)] at h
  rw [Real.norm_eq_abs]
  refine le_trans (by simpa using h : |H (w/r)-H (z/r)| ≤ 4*(|w-z|/r)) ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) ha hr.1.le)
    (by norm_num)

theorem cell_continuous (ha : 0 < a) (hab : a < b)
    (hb : PivotBounds F J) (hs : CanShift F J) :
    ContinuousOn (fun w => cell F J w a b) (Set.Ici 0) := by
  let K : NNReal := ⟨4/a*|b-a|,by positivity⟩
  have lip : LipschitzOnWith K
      (fun w => cell F J w a b) (Set.Ici 0) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro w hw z hz
    rw [Real.dist_eq,Real.dist_eq]
    exact cell_weight_bound F ha hab hb hs hw hz
  exact lip.continuousOn

theorem direct_continuous (s : ℂ_[p]) (hs : VBound p.val s 0) :
    ContinuousOn (direct F s) (Set.Ici 0) := by
  obtain ⟨h1,h2,h21,h22,h12,h121⟩ := joint_pivot_bounds F s hs
  change ContinuousOn (fun w => direct F s w) (Set.Ici 0)
  by_cases hp : p.val=2
  · simp only [direct,ite_eq_left hp]
    exact ((cell_continuous F (a:=1/2) (b:=8/15) (by norm_num) (by norm_num) h21 (shift21 F s)).add
      (cell_continuous F (a:=8/15) (b:=4/5) (by norm_num) (by norm_num) h22 (shift22 F s))).add
        (cell_continuous F (a:=4/5) (b:=1) (by norm_num) (by norm_num) h121 (shift121 F s))
  by_cases hq : p.val=3
  · simp only [direct,ite_eq_right hp,ite_eq_left hq]
    exact ((cell_continuous F (a:=1/3) (b:=3/5) (by norm_num) (by norm_num) h2 (shift2 F s)).add
      (cell_continuous F (a:=3/5) (b:=4/5) (by norm_num) (by norm_num) h21 (shift21 F s))).add
        (cell_continuous F (a:=4/5) (b:=1) (by norm_num) (by norm_num) h12 (shift12 F s))
  · simp only [direct,ite_eq_right hp,ite_eq_right hq]
    exact ((cell_continuous F (a:=1/5) (b:=4/15) (by norm_num) (by norm_num) h1 (shift1 F s)).add
      (cell_continuous F (a:=4/15) (b:=4/5) (by norm_num) (by norm_num) h2 (shift2 F s))).add
        (cell_continuous F (a:=4/5) (b:=1) (by norm_num) (by norm_num) h1 (shift1 F s))

end
end Global366
#print axioms Global366.cell_weight_bound
#print axioms Global366.cell_continuous
#print axioms Global366.direct_continuous
