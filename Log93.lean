import Price93
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

/- Exact elementary bounds for the constants in the gap-one specialization. -/
namespace Spectral93
open Real

def polysum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => polysum x n + x^n / (n.factorial : ℚ)

theorem poly_le (t : ℚ) (ht : 0 ≤ t) (n : ℕ) : (polysum t n : ℝ) ≤ exp t := by
  have he (m : ℕ) : (polysum t m : ℝ) =
      ∑ i ∈ Finset.range m, (t : ℝ)^i / i.factorial := by
    induction m with
    | zero => simp [polysum]
    | succ m ih =>
      rw [polysum, Finset.sum_range_succ]
      push_cast
      rw [ih]
  rw [he]
  exact sum_le_exp_of_nonneg (by exact_mod_cast ht) n

theorem log_hi {x : ℝ} (b t : ℚ) (k : ℕ) (hx : 0 < x) (hb : x ≤ b) (ht : 0 ≤ t)
    (hc : b * 2^k ≤ polysum t 26) :
    log x ≤ (t : ℝ) - k * 0.6931471803 := by
  have hh : x * 2^k ≤ exp t := calc
    _ ≤ (b : ℝ)*2^k := by gcongr
    _ ≤ (polysum t 26 : ℝ) := by exact_mod_cast hc
    _ ≤ exp t := poly_le t ht _
  have h := (log_le_iff_le_exp (by positivity : 0 < x * 2^k)).mpr hh
  rw [log_mul hx.ne' (by positivity),log_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem log_lo {x : ℝ} (a t : ℚ) (k : ℕ) (ha : (a : ℝ) ≤ x) (hp : 0 < a) (ht : 0 ≤ t)
    (hc : 2^k ≤ a * polysum t 26) :
    k * 0.6931471803 - (t : ℝ) ≤ log x := by
  have hpa : 0 < (a : ℝ) := by exact_mod_cast hp
  have hx := hpa.trans_le ha
  have hh : (2:ℝ)^k ≤ x * exp t := calc
    _ ≤ (a : ℝ)*(polysum t 26 : ℝ) := by exact_mod_cast hc
    _ ≤ (a : ℝ)*exp t := mul_le_mul_of_nonneg_left (poly_le t ht _) hpa.le
    _ ≤ x * exp t := mul_le_mul_of_nonneg_right ha (exp_pos _).le
  have h := log_le_log (by positivity) hh
  rw [log_mul hx.ne' (exp_pos _).ne',log_pow,log_exp] at h
  linarith only [h,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]

/-- A downward rounded harmonic sum, in blocks. -/
def rounded : ℕ → ℕ → ℕ
  | 0,i => 10^12 / (i+1)
  | k+1,i => rounded k i + rounded k (i+2^k)

theorem rounded_le (k i : ℕ) :
    (rounded k i : ℚ) / 10^12 ≤ harmonic (i+2^k) - harmonic i := by
  induction k generalizing i with
  | zero =>
    rw [rounded,pow_zero,harmonic_succ,add_sub_cancel_left]
    have hd := Nat.div_mul_le_self (10^12) (i+1)
    rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity),one_mul]
    exact_mod_cast hd
  | succ k ih =>
    rw [rounded,Nat.cast_add,add_div,show i+2^(k+1)=i+2^k+2^k by ring]
    linarith only [ih i, ih (i+2^k)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem gamma : 0.57714 ≤ eulerMascheroniConstant := by
  have hc : 9588190042186 ≤ rounded 13 0 := by decide +kernel
  have h := rounded_le 13 0
  rw [Nat.zero_add,harmonic_zero,sub_zero] at h
  have hq : (9588190042186 : ℚ) / 10^12 ≤ harmonic (2^13) :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)) h
  have lift (x : ℚ) (hx : 9588190042186 / 10^12 ≤ x) : (9588190042186:ℝ)/10^12 ≤ x := by
    have hs := (Rat.cast_le (K := ℝ)).mpr hx
    push_cast at hs
    exact hs
  have hr := lift _ hq
  have ht := eulerMascheroniSeq_lt_eulerMascheroniConstant (2^13-1)
  rw [eulerMascheroniSeq, show ((((2^13-1:ℕ):ℝ))+1) = 2^13 by norm_num,log_pow] at ht
  have he := harmonic_succ (2^13-1)
  rw [show (2:ℕ)^13-1+1=2^13 by decide] at he
  rw [he] at hr
  push_cast at hr
  norm_num only [Nat.cast_ofNat] at ht
  linarith only [hr,ht,log_two_lt_d9]
theorem gamma0 : 2.415 ≤ eulerMascheroniConstant + log (2*π) := by
  have h := log_lo (x:=2*π) 6.283184 (24157/100000) 3
    (by push_cast; linarith only [pi_gt_d6]) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h
  linarith only [gamma,h]

end Spectral93
