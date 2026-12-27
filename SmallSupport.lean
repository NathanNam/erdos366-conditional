import GridFull

/-! Compare a putative set of 60 distinct primes against the first
60 primes. The product test is an exact natural number inequality. -/
namespace Global366
open Profile366 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000


set_option maxRecDepth 6000
set_option exponentiation.threshold 500

private def low : Finset ℕ := (range 282).filter Nat.Prime

theorem first_sixty : low.card = 60 ∧ 2^383 < ∏ x ∈ low, x := by
  decide +kernel

theorem small_support (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q)
    (hl : (∑ p ∈ S, log p) < 383 * log 2) : S.card ≤ 59 := by
  have hprod := log_lt_log (by positivity : (0:ℝ)<2^383)
    (show (2:ℝ)^383 < ∏ x ∈ low, (x:ℝ) by rw [←Nat.cast_prod]; exact_mod_cast first_sixty.2)
  rw [Real.log_pow,Real.log_prod (fun q hq => by
    exact_mod_cast (mem_filter.mp hq).2.ne_zero)] at hprod
  push_cast at hprod
  by_contra! hc
  have hle : low.card ≤ S.card := by rw [first_sixty.1]; omega
  have hn : (low \ S).card ≤ (S \ low).card := by
    rw [card_sdiff,card_sdiff,inter_comm S low]
    omega
  have h1 : (∑ q ∈ low \ S, log q) ≤ (low \ S).card * log 282 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    have h := mem_filter.mp (mem_sdiff.mp hq).1
    exact log_le_log (by exact_mod_cast h.2.pos)
      (by exact_mod_cast (mem_range.mp h.1).le)
  have h2 : (S \ low).card * log 282 ≤ ∑ q ∈ S \ low, log q := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hs,hno⟩ := mem_sdiff.mp hq
    have hq' : 282 ≤ q := le_of_not_gt (fun lt => hno (mem_filter.mpr ⟨mem_range.mpr lt,hp q hs⟩))
    exact log_le_log (by norm_num) (by exact_mod_cast hq')
  have h := h1.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (log_nonneg (by norm_num : (1:ℝ)≤282))).trans h2)
  have h3 := sum_inter_add_sum_sdiff low S (fun x : ℕ => log x)
  have h4 := sum_inter_add_sum_sdiff S low (fun x : ℕ => log x)
  rw [inter_comm S low] at h4
  linarith only [h,h3,h4,hprod,hl]

theorem support_59 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hua : a < 2^456) (hub : b < 2^456)
    (h3 : Nat.Full 3 a) (h2 : Nat.Full 2 b) :
    ((primes a b).subtype Nat.Prime).card ≤ 59 := by
  have hp : ∀ p ∈ primes a b, Nat.Prime p := fun _ h => prime_mem h
  have hi := support_bits_full ha hb hua hub h3 h2
  rw [Finset.sum_subtype_of_mem (fun q : ℕ => log (q:ℝ)) hp] at hi
  rw [card_subtype,filter_true_of_mem hp]
  exact small_support _ hp hi

end
end Global366

#print axioms Global366.first_sixty
#print axioms Global366.support_59
