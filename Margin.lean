import MarkProfile
/- How much would a solution have to violate the explicit profile by?
   The sharpened fee estimate is from the earlier OneMark93.lean. -/
namespace Spectral93
open Real
set_option maxHeartbeats 6000000 in
theorem fee_sharp :
    (C + Dplus + ((11:ℝ)/12 * log 2 + 4/15 * log 3)) / (4/3) ≤ -0.64375 := by
  norm_num [C, Dplus, diagonal, cross, reflection, F]
  linarith only [gamma0,log_three.2,log_two_lt_d9, log_1.1, log_1.2, log_3.1, log_3.2, log_4.1, log_4.2, log_6.1, log_6.2, log_7.1, log_7.2, log_8.1, log_8.2, log_9.1, log_9.2, log_11.1, log_11.2, log_12.1, log_12.2, log_16.1, log_16.2, log_18.1, log_18.2, log_19.1, log_19.2, log_24.1, log_24.2, log_27.1, log_27.2, log_30.1, log_30.2]
end Spectral93

namespace Profile366
open Finset Real Weighted93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

def excess (a b : ℕ) : ℝ :=
  localSum a b (usePlan a) - (arch a b + (Spectral93.C+Spectral93.Dplus+contact)/mass)

theorem violation {a b : ℕ} (ha : 2^60≤a) (adj : a+1=b ∨ b+1=a)
    (bad : 2^186 * penalty a b ≤ weight a) : 1/400 < excess a b := by
  have ha' : 0<a := by omega
  have hb : 0<b := by omega
  have row (p : ℕ) (hp : p ∈ primes a b) :
      price (a.factorization p)*log p - score p (a.factorization p) (b.factorization p) (usePlan a p)*log p ≤
      (debit p+Weighted93.slope*(loss (a.factorization p) (b.factorization p):ℝ)/2)*log p := by
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right (row_bound _ _ _ (disjoint hb adj (prime_mem hp)))
      (Real.log_natCast_nonneg _)
  have h := sum_le_sum row
  rw [sum_sub_distrib,price_sum ha',cost_sum] at h

  have hpos := penalty_pos a b
  have lb := log_le_log (by positivity : (0:ℝ)<2^186*penalty a b)
    (by exact_mod_cast bad : (2:ℝ)^186*penalty a b ≤ weight a)
  rw [log_mul (by positivity) (by positivity),log_pow] at lb
  norm_num only [Nat.cast_ofNat] at lb
  unfold Weighted93.slope rate at h
  unfold excess localSum contact mass
  linarith only [h,lb,Real.log_two_gt_d9,Spectral93.log_three.2,
    Spectral93.fee_sharp,arch_upper (b:=b) ha]

theorem counterexample (scan : Weighted93.Scan) {n : ℕ} (hn : 0<n) (h2 : Nat.Full 2 n)
    (h3 : Nat.Full 3 (n+1)) : 2^60<n+1 ∧ 1/400 < excess (n+1) n := by
  have h : Neighbours (n+1) n := ⟨by omega,hn,h3,h2,.inr rfl⟩
  have miss : ¬ (n+1≤2^60 ∨ weight (n+1)≤2^186) := by
    intro inner
    obtain ⟨x,y,z,hx,hy,hz,sf,ha,hw⟩ := cube_full_factors h.1 h3
    rw [hw,ha] at inner
    rcases scan x y z n hx hy hz hn sf h2 (.inr ha) inner with v|v <;> omega
  push Not at miss
  refine ⟨miss.1,violation miss.1.le h.2.2.2.2 ?_⟩
  rw [no_penalty h,mul_one]
  exact miss.2.le

theorem tolerant (estimate : ∀ a b : ℕ, 36≤a → (a+1=b ∨ b+1=a) → excess a b ≤ 1/400)
    (scan : Weighted93.Scan) : ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  obtain ⟨hi,viol⟩ := counterexample scan hn h2 h3
  exact viol.not_ge (estimate _ _ (by omega) (.inr rfl))
end
end Profile366
#check Profile366.violation
#check Profile366.counterexample
#check Profile366.tolerant
#print axioms Profile366.violation
#print axioms Profile366.counterexample
#print axioms Profile366.tolerant
