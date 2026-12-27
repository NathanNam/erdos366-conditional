import GridSupport
import Conditional366

/-! When the two input integers are 3-full and 2-full, a distinct prime
    contributes at most one third or one half of the corresponding term
    in their logarithmic factorizations. Adjacency is unnecessary. -/
namespace Global366
open Finset Real Profile366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600
variable {a b : ℕ}

theorem support_bits_full (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456)
    (h3 : Nat.Full 3 a) (h2 : Nat.Full 2 b) :
    (∑ p ∈ (primes a b).subtype Nat.Prime, Real.log p.val) < 383 * log 2 := by
  have hp : ∀ p ∈ primes a b, Nat.Prime p := fun _ h => prime_mem h
  have hsel : (2*3).primeFactors ⊆ primes a b := by
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 ≠ 0),
      Nat.prime_two.primeFactors,Nat.prime_three.primeFactors]
    intro x hx
    simp only [mem_union,mem_singleton] at hx
    exact hx.elim (fun e => by simp [primes,e]) (fun e => by simp [primes,e])
  have hab := Weighted93.log_sum (show 0 < 2*3 by decide) hsel hp
  have ham := Weighted93.log_sum ha (S:=primes a b) (by
    intro x hx
    simp [primes,hx]) hp
  have hbm := Weighted93.log_sum hb (S:=primes a b) (by
    intro x hx
    simp [primes,hx]) hp
  have hle (p : ℕ) (h : p ∈ primes a b) :
      log (p:ℝ) ≤ (((2*3).factorization p : ℝ) +
        (a.factorization p:ℝ)/3 + (b.factorization p:ℝ)/2)*log p := by
    apply le_mul_of_one_le_left (Real.log_natCast_nonneg _)
    have h₁ : (0:ℝ) ≤ (2*3).factorization p := by positivity
    have h₂ : (0:ℝ) ≤ a.factorization p := by positivity
    have h₃ : (0:ℝ) ≤ b.factorization p := by positivity
    have pp := hp p h
    simp only [primes,mem_insert,mem_union] at h
    rcases h with h|h|h|h
    · have hv : (1:ℝ) ≤ (2*3).factorization p := by
        exact_mod_cast pp.factorization_pos_of_dvd (by decide : 2*3 ≠ 0) (by rw [h]; decide)
      linarith only [hv,h₂,h₃]
    · have hv : (1:ℝ) ≤ (2*3).factorization p := by
        exact_mod_cast pp.factorization_pos_of_dvd (by decide : 2*3 ≠ 0) (by rw [h]; decide)
      linarith only [hv,h₂,h₃]
    · have hv : (3:ℝ) ≤ a.factorization p := by
        exact_mod_cast (pp.pow_dvd_iff_le_factorization ha.ne').mp (h3 p h)
      linarith only [hv,h₁,h₃]
    · have hv : (2:ℝ) ≤ b.factorization p := by
        exact_mod_cast (pp.pow_dvd_iff_le_factorization hb.ne').mp (h2 p h)
      linarith only [hv,h₁,h₂]
  have htotal := sum_le_sum hle
  simp only [add_mul,div_mul_eq_mul_div,sum_add_distrib,← Finset.sum_div,hab,ham,hbm] at htotal
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,log_mul (by norm_num) (by norm_num)] at htotal
  have h₁ := Real.log_lt_log (by positivity : 0 < (a:ℝ)) (by exact_mod_cast hua : (a:ℝ)<2^456)
  have h₂ := Real.log_lt_log (by positivity : 0 < (b:ℝ)) (by exact_mod_cast hub : (b:ℝ)<2^456)
  have h₃ := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ)<2^2 by norm_num)
  rw [log_pow,Nat.cast_ofNat] at h₁ h₂ h₃
  rw [Finset.sum_subtype_of_mem (fun q : ℕ => log (q:ℝ)) hp]
  linarith only [htotal,h₁,h₂,h₃]

theorem support_log_full (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456)
    (h3 : Nat.Full 3 a) (h2 : Nat.Full 2 b) :
    (∑ p ∈ (primes a b).subtype Nat.Prime, Real.log p.val) ≤ 266 := by
  linarith only [support_bits_full ha hb hua hub h3 h2,Real.log_two_lt_d9]

theorem support_card_full (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456)
    (h3 : Nat.Full 3 a) (h2 : Nat.Full 2 b) :
    ((primes a b).subtype Nat.Prime).card ≤ 383 := by
  have hi : ∀ p : Nat.Primes, log 2 ≤ log p.val :=
    fun p => Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le)
  have h := (sum_le_sum (s:=(primes a b).subtype Nat.Prime)
    (fun p _ => hi p)).trans_lt (support_bits_full ha hb hua hub h3 h2)
  rw [sum_const,nsmul_eq_mul] at h
  have h' := (mul_lt_mul_iff_left₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mp h
  exact_mod_cast h'.le

theorem support_prime_full (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456)
    (h3 : Nat.Full 3 a) (h2 : Nat.Full 2 b) {p : Nat.Primes}
    (hp : p ∈ (primes a b).subtype Nat.Prime) : p.val < 2^228 := by
  have h : p.val ∈ primes a b := Finset.mem_subtype.mp hp
  simp only [primes,mem_insert,mem_union] at h
  suffices hlt : p.val^2 < 2^456 by
    by_contra! hn
    have hq := Nat.pow_le_pow_left hn 2
    rw [← pow_mul] at hq
    exact hlt.not_ge hq
  rcases h with h|h|h|h
  · rw [h]
    decide
  · rw [h]
    decide
  · exact lt_of_le_of_lt (le_trans (Nat.pow_le_pow_right p.prop.pos (by decide : 2 ≤ 3))
      (Nat.le_of_dvd ha (h3 _ h))) hua
  · exact lt_of_le_of_lt (Nat.le_of_dvd hb (h2 _ h)) hub

end
end Global366
#print axioms Global366.support_bits_full
#print axioms Global366.support_log_full
#print axioms Global366.support_card_full
#print axioms Global366.support_prime_full
