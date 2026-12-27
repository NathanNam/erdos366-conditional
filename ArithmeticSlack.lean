import FinishStable
import Singletons

/-! Keep the portion of the violation above the threshold a = 2^93.
    The factor 3/2 converts an error in the spectral inequality to the
    normalization used by the arithmetic excess. -/
namespace Global366
open Profile366 Weighted93 Finset Real
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 600

theorem slack_violation {a b : ℕ} (ha : 2^60 ≤ a) (h : Weighted93.Neighbours a b)
    (bad : 2^186 ≤ Weighted93.weight a) :
    1/400 + 3/2 * max 0 (0.0102 * (Real.log a - 93*Real.log 2)) < Profile366.excess a b := by
  rcases le_total (0.0102 * (Real.log a - 93*Real.log 2)) 0 with hsmall|hbig
  · rw [max_eq_left hsmall,mul_zero,add_zero]
    exact violation ha h.2.2.2.2 (by rw [no_penalty h,mul_one]; exact bad)
  rw [max_eq_right hbig]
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
  have ha' := h.1
  have hw := Real.log_le_log (by positivity : (0:ℝ)<(a:ℝ)^2)
    (by exact_mod_cast square_le_weight ha' : (a:ℝ)^2 ≤ Weighted93.weight a)
  rw [log_pow,Nat.cast_ofNat] at hw
  unfold Weighted93.slope Weighted93.rate at hsum
  unfold Profile366.excess Profile366.localSum Profile366.contact Profile366.mass
  linarith only [hsum,hw,hbig,Real.log_two_gt_d9,Spectral93.log_three.2,
    Spectral93.fee_sharp,arch_upper (b:=b) ha]

end Global366
#print axioms Global366.slack_violation
