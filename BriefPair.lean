import Constants93

/-! Integer logarithm arguments for the symmetrized reciprocal kernel. -/
namespace Global366.Fixed
open Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem F_recip (j : ℕ) :
    Spectral93.F (1 / (j : ℝ)) = -Real.log j / j := by
  rw [Spectral93.F, one_div, Real.log_inv]
  ring

private theorem F_quot (z j k : ℝ) (hj : 0 < j) (hk : 0 < k) :
    Spectral93.F (z / (j * k)) = z / (j * k) * (log z - (log j + log k)) := by
  by_cases hz : z = 0
  · simp [Spectral93.F, hz]
  rw [Spectral93.F, log_div hz (mul_pos hj hk).ne', log_mul hj.ne' hk.ne']

/-- A single ordered pair in four times the sum of the archimedean
energy and the symmetrized product term. Includes the case j = k. -/
theorem pair_eq (j k : ℕ) (hj : 0 < j) (hk : 0 < k) :
    Spectral93.F |1/(j:ℝ) - 1/(k:ℝ)| - Spectral93.F (1/(j:ℝ)+1/(k:ℝ))
        - 2 * (Real.log j / k + Real.log k / j)
      = ((↑(j-k+(k-j) : ℕ) : ℝ) * Real.log (↑(j-k+(k-j) : ℕ) : ℝ) -
          ((↑(j+k : ℕ) : ℝ) * Real.log (↑(j+k : ℕ) : ℝ) +
            2 * (↑(j-k+(k-j) : ℕ) : ℝ) * Real.log (↑(max j k) : ℝ)))
        / (↑(j*k : ℕ) : ℝ) := by
  have hj' : 0 < (j : ℝ) := by positivity
  have hk' : 0 < (k : ℝ) := by positivity
  have hdiff : |1/(j:ℝ) - 1/(k:ℝ)| = |(k:ℝ)-j| / (j*k) := by
    rw [show 1/(j:ℝ) - 1/(k:ℝ) = ((k:ℝ)-j)/(j*k) by field_simp, abs_div,
      abs_of_pos (mul_pos hj' hk')]
  have hsum : 1/(j:ℝ) + 1/(k:ℝ) = ((j:ℝ)+k)/(j*k) := by
    field_simp
    ring
  rw [hdiff, hsum, F_quot _ _ _ hj' hk', F_quot _ _ _ hj' hk',
    Nat.cast_add j k, Nat.cast_mul]
  rcases le_total j k with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, max_eq_right h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    field_simp
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, max_eq_left h,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    field_simp
    ring

#print axioms F_recip
#print axioms pair_eq
end Global366.Fixed
