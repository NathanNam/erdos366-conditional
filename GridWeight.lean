import DirectComparison

/-! A uniform Lipschitz estimate on the integrated price in depth units.
    These constants use the three interval lengths and their left endpoints. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} (F : Fontaine p)

theorem grid_direct_bound {s : ℂ_[p]} (hs : VBound p.val s 0)
    {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    direct F s w - direct F s z ≤ 31/3 * |w-z| := by
  obtain ⟨h1,h2,h21,h22,h12,h121⟩ := joint_pivot_bounds F s hs
  have bound {J : F.A → ℝ → Prop} {a b : ℝ} (ha : 0 < a) (hab : a < b)
      (hb : PivotBounds F J) (hu : CanShift F J) :
      cell F J w a b - cell F J z a b ≤ 4/a*(b-a)*|w-z| := by
    have h := cell_weight_bound F ha hab hb hu hw hz
    rw [abs_of_pos (sub_pos.mpr hab)] at h
    exact (le_abs_self _).trans h
  by_cases hp : p.val=2
  · simp only [direct,ite_eq_left hp]
    linarith only [abs_nonneg (w-z),
      bound (a:=1/2) (b:=8/15) (by norm_num) (by norm_num) h21 (shift21 F s),
      bound (a:=8/15) (b:=4/5) (by norm_num) (by norm_num) h22 (shift22 F s),
      bound (a:=4/5) (b:=1) (by norm_num) (by norm_num) h121 (shift121 F s)]
  by_cases hq : p.val=3
  · simp only [direct,ite_eq_right hp,ite_eq_left hq]
    linarith only [abs_nonneg (w-z),
      bound (a:=1/3) (b:=3/5) (by norm_num) (by norm_num) h2 (shift2 F s),
      bound (a:=3/5) (b:=4/5) (by norm_num) (by norm_num) h21 (shift21 F s),
      bound (a:=4/5) (b:=1) (by norm_num) (by norm_num) h12 (shift12 F s)]
  · simp only [direct,ite_eq_right hp,ite_eq_right hq]
    linarith only [
      bound (a:=1/5) (b:=4/15) (by norm_num) (by norm_num) h1 (shift1 F s),
      bound (a:=4/15) (b:=4/5) (by norm_num) (by norm_num) h2 (shift2 F s),
      bound (a:=4/5) (b:=1) (by norm_num) (by norm_num) h1 (shift1 F s)]

theorem floor_step {w : ℝ} (hw : 0 ≤ w) (N : ℕ) (hN : 0 < N) :
    ∃ k : ℕ, (k:ℝ)/N ≤ w ∧ |w-(k:ℝ)/N| ≤ 1/(N:ℝ) := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hN
  let k := ⌊w*N⌋₊
  have hlo : (k:ℝ)/N ≤ w := (div_le_iff₀ h).mpr (Nat.floor_le (mul_nonneg hw h.le))
  refine ⟨k,hlo,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo),sub_le_iff_le_add,← add_div,le_div_iff₀ h,add_comm]
  exact (Nat.lt_floor_add_one _).le

end
end Global366
#print axioms Global366.grid_direct_bound
#print axioms Global366.floor_step
