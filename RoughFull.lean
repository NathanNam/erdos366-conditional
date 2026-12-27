import Finish93

/-! After removing prime factors up to 4096, a positive square-full
remainder below 4097^5 is a square or a cube. An exponent three leaves
no room for any other prime. -/
namespace Weighted93
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem roughFull {r : ℕ} (hr : 0 < r) (hu : r < 4097^5) (hf : Nat.Full 2 r)
    (hrough : ∀ p : ℕ, p.Prime → p ≤ 4096 → ¬ p ∣ r) :
    (∃ a : ℕ, r = a^2) ∨ ∃ a : ℕ, r = a^3 := by
  have large (p : ℕ) (hp : p ∈ r.primeFactors) : 4097 ≤ p := by
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hsmall
    exact hrough p h (by omega) hd
  by_cases h3 : ∃ p ∈ r.primeFactors, r.factorization p = 3
  · obtain ⟨p,hp,h3⟩ := h3
    have pp := (Nat.mem_primeFactors.mp hp).1
    have hd : p^3 ∣ r := (pp.pow_dvd_iff_le_factorization hr.ne').mpr h3.ge
    have he : r.primeFactors = {p} := by
      ext q
      rw [mem_singleton]
      refine ⟨fun hq => ?_,fun e => e.symm ▸ hp⟩
      by_contra hn
      have pq := (Nat.mem_primeFactors.mp hq).1
      have hcop := ((Nat.coprime_primes pp pq).mpr (Ne.symm hn)).pow 3 2
      have hlo : 4097^5 ≤ p^3*q^2 := by
        rw [show (5:ℕ) = 3+2 from rfl,pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (large p hp) _)
          (Nat.pow_le_pow_left (large q hq) _)
      exact hu.not_ge (hlo.trans (Nat.le_of_dvd hr (hcop.mul_dvd_of_dvd_of_dvd hd (hf q hq))))
    right
    refine ⟨p,?_⟩
    have hprod := Nat.prod_primeFactors_pow_eq_self93 hr.ne'
    rwa [he,prod_singleton,h3,eq_comm] at hprod
  · left
    refine ⟨∏ p ∈ r.primeFactors, p ^ (r.factorization p / 2),?_⟩
    rw [← prod_pow]
    apply (Nat.prod_primeFactors_pow_eq_self93 hr.ne').symm.trans
    apply prod_congr rfl
    intro p hp
    have pp := (Nat.mem_primeFactors.mp hp).1
    have hlo := (pp.pow_dvd_iff_le_factorization hr.ne').mp (hf p hp)
    have hhi : r.factorization p < 5 := by
      by_contra! he
      exact hu.not_ge ((Nat.pow_le_pow_left (large p hp) 5).trans
        (Nat.le_of_dvd hr ((pp.pow_dvd_iff_le_factorization hr.ne').mpr he)))
    have hn : r.factorization p ≠ 3 := fun h => h3 ⟨p,hp,h⟩
    rw [← pow_mul,show r.factorization p / 2 * 2 = r.factorization p by omega]

end Weighted93
#print axioms Weighted93.roughFull
