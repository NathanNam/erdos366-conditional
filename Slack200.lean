import ArithmeticSlack

/-! How much error can a larger arithmetic scan absorb?
The result is conditional only on the given pair and weight lower bound.
It does not assert that any additional scan has been run. -/
namespace Global366
open Profile366 Weighted93 Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 600

/-- A certified allowance in the one-mark normalization at k weight bits. -/
def bitTolerance (k : ℕ) : ℝ :=
  (2/3) * (Weighted93.slope * (k * log 2) / 2 -
    (0.59375 * log 2 + 1.1 * log 3) + 0.63375)

theorem bitTolerance_step (k : ℕ) :
    bitTolerance (k+1) - bitTolerance k = Weighted93.slope * log 2 / 3 := by
  unfold bitTolerance
  push_cast
  ring

theorem bitTolerance_step_bounds (k : ℕ) :
    0.0035446776 < bitTolerance (k+1) - bitTolerance k ∧
      bitTolerance (k+1) - bitTolerance k < 0.0035446777 := by
  rw [bitTolerance_step,Weighted93.slope,Weighted93.rate]
  constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]

theorem bitTolerance_200 : 0.0514157 < bitTolerance 200 := by
  unfold bitTolerance Weighted93.slope Weighted93.rate
  push_cast
  linarith only [Real.log_two_gt_d9,Spectral93.log_three.2]

theorem excess_weight_floor {a b : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b) :
    Weighted93.slope * log (Weighted93.weight a) / 2 -
      (0.59375 * log 2 + 1.1 * log 3) + 0.63375 ≤ Profile366.excess a b := by
  have row (p : ℕ) (hp : p ∈ primes a b) :
      price (a.factorization p)*log p -
        Profile366.score p (a.factorization p) (b.factorization p) (usePlan a p)*log p ≤
      (debit p+Weighted93.slope*(loss (a.factorization p) (b.factorization p):ℝ)/2)*log p := by
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right
      (row_bound _ _ _ (Profile366.disjoint h.2.1 h.2.2.2.2 (prime_mem hp)))
      (Real.log_natCast_nonneg _)
  have hsum := sum_le_sum row
  rw [sum_sub_distrib,price_sum h.1,Profile366.cost_sum,no_penalty h,Nat.cast_one,log_one] at hsum
  unfold Profile366.excess Profile366.localSum Profile366.contact Profile366.mass
  linarith only [hsum,Spectral93.fee_sharp,arch_upper (b:=b) ha]

/-- The lower bound on log W is the better of the scan threshold
and twice log a. The two expressions agree at log a = k log 2 / 2. -/
theorem violation_bits {a b k : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b)
    (bad : 2^k ≤ Weighted93.weight a) :
    3/2 * (bitTolerance k + max 0
      (2/3 * Weighted93.slope * (Real.log a - k*Real.log 2/2))) ≤ Profile366.excess a b := by
  have h1 := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^k)
    (by exact_mod_cast bad : (2:ℝ)^k ≤ Weighted93.weight a)
  rw [log_pow] at h1
  have ha' := h.1
  have h2 := Real.log_le_log (by positivity : (0:ℝ)<(a:ℝ)^2)
    (by exact_mod_cast square_le_weight ha' : (a:ℝ)^2 ≤ Weighted93.weight a)
  rw [log_pow,Nat.cast_ofNat] at h2
  apply le_trans _ (excess_weight_floor ha h)
  unfold bitTolerance Weighted93.slope Weighted93.rate
  rcases le_total 0 ((2:ℝ)/3 * (0.7894/8-1/12) * (Real.log a - k*Real.log 2/2)) with he|he
  · rw [max_eq_right he]
    linarith only [h2]
  · rw [max_eq_left he]
    linarith only [h1]

theorem violation200_strong {a b : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b)
    (bad : 2^200 ≤ Weighted93.weight a) :
    3/2 * (0.0514157 + max 0 (0.0102 * (Real.log a - 100*Real.log 2))) < Profile366.excess a b := by
  apply lt_of_lt_of_le _ (violation_bits ha h bad)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply add_lt_add_of_lt_of_le bitTolerance_200
  unfold Weighted93.slope Weighted93.rate
  push_cast
  apply max_le (le_max_left ..)
  rcases le_total (Real.log a - 100*Real.log 2) 0 with he|he
  · exact le_trans (by linarith only [he]) (le_max_left ..)
  · exact le_trans (by linarith only [he]) (le_max_right ..)

theorem violation200sharp {a b : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b)
    (bad : 2^200 ≤ Weighted93.weight a) :
    3/2 * (0.0514 + max 0 (0.0102 * (Real.log a - 100*Real.log 2))) < Profile366.excess a b := by
  linarith only [violation200_strong ha h bad]

theorem violation200_0512 {a b : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b)
    (bad : 2^200 ≤ Weighted93.weight a) :
    3/2 * (0.0512 + max 0 (0.0102 * (Real.log a - 100*Real.log 2))) < Profile366.excess a b := by
  linarith only [violation200_strong ha h bad]

theorem violation200 {a b : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b)
    (bad : 2^200 ≤ Weighted93.weight a) :
    3/2 * (0.051 + max 0 (0.0102 * (Real.log a - 100*Real.log 2))) < Profile366.excess a b := by
  linarith only [violation200_strong ha h bad]

end
end Global366
#check Global366.violation200
#print axioms Global366.bitTolerance_step
#print axioms Global366.bitTolerance_step_bounds
#print axioms Global366.bitTolerance_200
#print axioms Global366.excess_weight_floor
#print axioms Global366.violation_bits
#print axioms Global366.violation200_strong
#print axioms Global366.violation200_0512
#print axioms Global366.violation200
#print axioms Global366.violation200sharp
