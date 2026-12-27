import QuarticProfile

/-! Independent lower enclosure for the spectral fee. The earlier
reduction used only the opposite inequality. -/
namespace Global366
open Spectral93 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem rounded_hi (k i : ℕ) :
    harmonic (i+2^k) - harmonic i ≤ ((rounded k i : ℚ) + 2^k) / 10^12 := by
  induction k generalizing i with
  | zero =>
    rw [rounded,pow_zero,harmonic_succ,add_sub_cancel_left,pow_zero]
    have hd := @Nat.lt_div_mul_add (10^12) (i+1) (by omega)
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num),one_mul,add_mul,one_mul]
    exact_mod_cast hd.le
  | succ k ih =>
    rw [rounded,Nat.cast_add,show i+2^(k+1)=i+2^k+2^k by ring, pow_succ (2:ℚ)]
    linarith only [ih i, ih (i+2^k)]

set_option maxRecDepth 8192 in
theorem gamma_upper : eulerMascheroniConstant + log (2*π) ≤ 2.4153 := by
  have hc : rounded 12 0 + 2^12 ≤ 8895103899149 := by decide +kernel
  have h := rounded_hi 12 0
  rw [Nat.zero_add,harmonic_zero,sub_zero] at h
  have hq : harmonic (2^12) ≤ (8895103899149:ℚ) / 10^12 :=
    h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
  have hr := (Rat.cast_le (K:=ℝ)).mpr hq
  have ht := eulerMascheroniConstant_lt_eulerMascheroniSeq' (2^12)
  rw [eulerMascheroniSeq',ite_eq_right (by decide)] at ht
  push_cast at ht hr
  rw [show (4096:ℝ)=2^12 by norm_num,log_pow] at ht
  have hu := log_hi (x:=2*π) 6.283186 1.83788 0
    (by positivity) (by push_cast; linarith only [pi_lt_d6])
    (by norm_num) (by decide +kernel)
  norm_num at hu
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [hr,ht,hu,log_two_gt_d9]

theorem fee_lower :
    -0.6441 ≤ (C + Dplus + ((11:ℝ)/12 * log 2 + 4/15 * log 3)) / (4/3) := by
  norm_num [C, Dplus, diagonal, cross, reflection, F]
  linarith only [gamma_upper,log_three.1,log_two_gt_d9, log_1.1, log_1.2, log_3.1, log_3.2, log_4.1, log_4.2, log_6.1, log_6.2, log_7.1, log_7.2, log_8.1, log_8.2, log_9.1, log_9.2, log_11.1, log_11.2, log_12.1, log_12.2, log_16.1, log_16.2, log_18.1, log_18.2, log_19.1, log_19.2, log_24.1, log_24.2, log_27.1, log_27.2, log_30.1, log_30.2]

theorem zero_bounds :
    -0.0864 * log 3 ≤ (log 3/2 + (C+Dplus+Profile366.contact)/Profile366.mass) ∧
    (log 3/2 + (C+Dplus+Profile366.contact)/Profile366.mass) ≤ -0.0857 * log 3 := by
  unfold Profile366.contact Profile366.mass
  constructor
  · linarith only [fee_lower,log_three.1]
  · linarith only [fee_bound,log_three.2]

theorem zero_margin :
    Profile366.mass/2 * (3/40*log 2 + (-1/5)*log 3) - Profile366.contact/2 + 0.0485 ≤
    Profile366.mass/2 * log (√3) + (C+Dplus)/2 := by
  rw [log_sqrt (by norm_num)]
  unfold Profile366.contact Profile366.mass
  linarith only [fee_lower,log_three.1,log_two_lt_d9]

end
end Global366
#print axioms Global366.fee_lower
#print axioms Global366.zero_bounds
#print axioms Global366.zero_margin
