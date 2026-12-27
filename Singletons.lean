import Conditional366

namespace Profile366
open Finset Weighted93
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option exponentiation.threshold 1000

/-- A quantitative consequence even when the neighbor need not be powerful. -/
def once (b : ℕ) : ℕ :=
  ∏ p ∈ b.primeFactors, if b.factorization p=1 then p else 1

theorem singletons {a b : ℕ} (ha : 0<a) (f : Nat.Full 3 a) :
    penalty a b = (once b)^53 := by
  have ext : once b =
      ∏ p ∈ primes a b, if b.factorization p=1 then p else 1 := by
    unfold once
    apply prod_subset (fun p hp => by simp [primes,hp])
    intro p _ h
    have z : b.factorization p=0 := by
      simpa only [Finsupp.mem_support_iff,not_not] using
        (show p ∉ b.factorization.support by simpa only [Nat.support_factorization] using h)
    simp [z]
  rw [ext,←Finset.prod_pow]
  unfold penalty
  apply prod_congr rfl
  intro p h
  have v := gap ha f p (prime_mem h)
  by_cases c : b.factorization p=1 <;>
    simp [loss,c,show a.factorization p≠1 by omega,show a.factorization p≠2 by omega]

theorem square_le_weight {a : ℕ} (ha : 0<a) : a^2 ≤ weight a := by
  calc
    a^2 = (∏ p ∈ a.primeFactors, p^(a.factorization p))^2 := by
      rw [Nat.prod_primeFactors_pow_eq_self93 ha.ne']
    _ ≤ weight a := by
      rw [←Finset.prod_pow]
      unfold weight
      apply Finset.prod_le_prod
      intro p hp
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by unfold wt;omega)

theorem force_singletons (q : QuarticProfile) {a b : ℕ} (ha : 2^60≤a)
    (f : Nat.Full 3 a) (adj : a+1=b ∨ b+1=a) : a^2 < 2^186 * (once b)^53 := by
  have big : 0<a := by omega
  have h := weighted q ha adj
  rw [singletons big f] at h
  exact (square_le_weight big).trans_lt h

theorem cubic_neighbors (q : QuarticProfile) {t b : ℕ} (ht : 2^20≤t)
    (adj : t^3+1=b ∨ b+1=t^3) : t^6 < 2^186 * (once b)^53 := by
  have f : Nat.Full 3 (t^3) := by
    intro p h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) _
  have h : 2^60 ≤ t^3 := Nat.pow_le_pow_left ht 3
  rw [show t^6=(t^3)^2 by ring]
  exact force_singletons q h f adj

end Profile366
#check Profile366.force_singletons
#check Profile366.cubic_neighbors
#print axioms Profile366.force_singletons
#print axioms Profile366.cubic_neighbors
