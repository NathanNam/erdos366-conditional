import ProfileBound

/-! The support is exactly the prime support of 6ab. Its logarithmic
    size controls the grid error without a field-degree multiplier. -/
namespace Global366
open Finset Real Profile366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option exponentiation.threshold 600
variable {a b : ℕ}

theorem support_log_le (ha : 0 < a) (hb : 0 < b) :
    (∑ p ∈ (primes a b).subtype Nat.Prime, Real.log p.val) ≤
      log 2 + log 3 + log a + log b := by
  have he : (2*(3*(a*b))).primeFactors = primes a b := by
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by positivity),
      Nat.primeFactors_mul (by decide : 3 ≠ 0) (by positivity),
      Nat.primeFactors_mul ha.ne' hb.ne',Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
    rw [Finset.singleton_union,Finset.singleton_union,primes]
  have hp : ∀ p ∈ primes a b, Nat.Prime p := fun _ h => prime_mem h
  have h : 0 < 2*(3*(a*b)) := by positivity
  have hsum := Weighted93.log_sum h he.subset hp
  push_cast at hsum
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity)] at hsum
  rw [Finset.sum_subtype_of_mem (fun q : ℕ => log (q:ℝ)) hp]
  have hle (p : ℕ) (h₁ : p ∈ primes a b) :
      log (p:ℝ) ≤ ((2*(3*(a*b))).factorization p : ℝ) * log p := by
    rw [← he,Nat.mem_primeFactors] at h₁
    have h₂ := h₁.1.factorization_pos_of_dvd h₁.2.2 h₁.2.1
    exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast h₂)
  linarith only [sum_le_sum hle,hsum]

theorem support_log_bits (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456) :
    (∑ p ∈ (primes a b).subtype Nat.Prime, Real.log p.val) < 915 * log 2 := by
  have h₁ := Real.log_lt_log (by positivity : 0 < (a:ℝ)) (by exact_mod_cast hua : (a:ℝ)<2^456)
  have h₂ := Real.log_lt_log (by positivity : 0 < (b:ℝ)) (by exact_mod_cast hub : (b:ℝ)<2^456)
  have h₃ := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ)<2^2 by norm_num)
  rw [log_pow,Nat.cast_ofNat] at h₁ h₂ h₃
  linarith only [support_log_le ha hb,h₁,h₂,h₃]

theorem support_log (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456) :
    (∑ p ∈ (primes a b).subtype Nat.Prime, Real.log p.val) ≤ 636 := by
  linarith only [support_log_bits ha hb hua hub,Real.log_two_lt_d9]

theorem support_card (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456) :
    ((primes a b).subtype Nat.Prime).card ≤ 915 := by
  have hi : ∀ p : Nat.Primes, log 2 ≤ log p.val :=
    fun p => Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
  have h := (sum_le_sum (s:=(primes a b).subtype Nat.Prime)
    (fun p _ => hi p)).trans_lt (support_log_bits ha hb hua hub)
  rw [sum_const,nsmul_eq_mul] at h
  have h' := (mul_lt_mul_iff_left₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mp h
  exact_mod_cast h'.le

end
end Global366
#print axioms Global366.support_log_le
#print axioms Global366.support_log_bits
#print axioms Global366.support_log
#print axioms Global366.support_card
