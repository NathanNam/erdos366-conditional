import BriefIndex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Lebesgue integration of constant levels and finite unit-cell partitions. -/
namespace Global366.Fixed
open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem length_cell (c : ℝ) (j : ℕ) (hj : 0 < j) :
    IntegrableOn (fun u : ℝ => c / u^2) (Set.Ico (j:ℝ) (j+1)) ∧
    (∫ u in Set.Ico (j:ℝ) (j+1), c / u^2) = c / ((j:ℝ)*(j+1)) := by
  have h : 0 < (j:ℝ) := by positivity
  have h' : 0 < (j:ℝ) + 1 := by positivity
  have hle : (j:ℝ) ≤ j+1 := by linarith
  constructor
  · have hc : ContinuousOn (fun u : ℝ => c / u^2) (Set.Icc (j:ℝ) (j+1)) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun _ hu => (pow_pos (h.trans_le hu.1) 2).ne')
    exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have he : ∀ x : ℝ, c / x ^ 2 = c * x ^ (-2 : ℤ) := by
      intro x
      rw [div_eq_mul_inv, zpow_neg]
      rfl
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,
      integral_zpow (Or.inr ⟨by decide, notMem_uIcc_of_lt h h'⟩)]
    norm_num
    field_simp
    ring

theorem cutoff_sum (f : ℝ → ℝ)
    (hf : ∀ j : ℕ, 1 ≤ j → j < 192 → IntegrableOn f (Set.Ico (j:ℝ) (j+1))) :
    (∫ u in Set.Ico (1:ℝ) 192, f u) =
      ∑ m ∈ Finset.range 191, ∫ u in Set.Ico ((m+1 : ℕ):ℝ) (((m+1:ℕ):ℝ)+1), f u := by
  let a (i : ℕ) := ((i+1:ℕ):ℝ)
  have ha (i : ℕ) : a (i+1) = a i + 1 := Nat.cast_succ _
  have hint (i : ℕ) (hi : i < 191) : IntervalIntegrable f volume (a i) (a (i+1)) := by
    rw [ha, intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)]
    exact hf (i+1) (by omega) (by omega)
  have hstart : a 0 = 1 := by norm_num [a]
  have hend : a 191 = 192 := by norm_num [a]
  have hs := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hstart, hend] at hs
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 192),
    ← hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, intervalIntegral.integral_of_le (by linarith : a i ≤ a i + 1),
    integral_Ico_eq_integral_Ioc]

end Global366.Fixed
#print axioms Global366.Fixed.length_cell
#print axioms Global366.Fixed.cutoff_sum
