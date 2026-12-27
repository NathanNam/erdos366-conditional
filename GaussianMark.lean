import BestMark
import GaussianThree
import GaussianArch
import GaussianGood

/-! The Gaussian comparison over an arbitrary number field containing
    a square root of −1. Under the binary ceiling, the normalized weights
    give at most one binary contribution, independent of the field. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {i : E}

theorem gaussianNonrational (hi : i^2 = -1) : Nonrational 1 i := by
  constructor
  · intro e
    simp [e] at hi
  intro q he
  have h := congrArg (fun a : E => a^2) he
  rw [one_pow,mul_pow,hi,mul_neg_one] at h
  have bad : (1:ℚ) = -q^2 := by exact_mod_cast h
  linarith [sq_nonneg q]

theorem gaussianPeakCap {b : ℝ} (hi : i^2 = -1)
    (htwo : ∀ {p : Nat.Primes} {j : ℂ_[p]} {t : Test p},
      p.val=2 → j^2 = -1 → Fits t 1 j → net t ≤ b) :
    peak 1 i ≤ b := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hn := gaussianNonrational hi
  have bound (p : Nat.Primes) (u : ℝ)
      (hp : ∀ (j : ℂ_[p]) (t : Test p), j^2 = -1 → Fits t 1 j → net t ≤ u) :
      peakAt 1 i p ≤ u := by
    have he : u = ∑ v : PPlace E p.val, v.place.weight * u := by
      rw [← sum_mul,sum_weights,one_mul]
    unfold peakAt
    conv_rhs => rw [he]
    apply sum_le_sum
    intro v _
    obtain ⟨t,ht,_,eq,_⟩ := top_attained hn p v
    have hz : (atPlace p v i)^2 = -1 := by simpa using congrArg (atPlace p v) hi
    rw [map_one] at ht
    rw [← eq]
    exact mul_le_mul_of_nonneg_left (hp _ _ hz ht) (Place.weight_pos v.place).le
  obtain ⟨S,hS⟩ := markSupport_exists 1 i hn
  have hS' : MarkSupport 1 i (insert q S) :=
    fun p hp => hS p (fun e => hp (mem_insert_of_mem e))
  rw [(peak_finite hn hS').2]
  rw [← add_sum_erase _ _ (mem_insert_self q S)]
  refine add_le_of_le_of_nonpos ?_ (sum_nonpos ?_)
  · exact bound q _ (fun _ _ => htwo rfl)
  · intro p hp
    have hne := (mem_erase.mp hp).1
    apply bound
    intro j t hj ht
    by_cases h3 : p.val = 3
    · exact gaussianThree h3 hj ht
    have h2 : p.val ≠ 2 := fun h => hne (Subtype.ext h)
    have h4 : p.val ≠ 4 := by
      intro h
      have hh := p.prop
      rw [h] at hh
      exact (by decide : ¬Nat.Prime 4) hh
    have h := p.prop.two_le
    exact gaussianGood (by omega) hj ht

theorem gaussianPeakOfTwo (hi : i^2 = -1)
    (htwo : ∀ {p : Nat.Primes} {j : ℂ_[p]} {t : Test p},
      p.val=2 → j^2 = -1 → Fits t 1 j → net t ≤ 11/60 * Real.log 2) :
    peak 1 i ≤ 11/60 * Real.log 2 :=
  gaussianPeakCap hi htwo

theorem gaussianMarkOfTwo (hi : i^2 = -1)
    (htwo : ∀ {p : Nat.Primes} {j : ℂ_[p]} {t : Test p},
      p.val=2 → j^2 = -1 → Fits t 1 j → net t ≤ 11/60 * Real.log 2) :
    markBound 1 i :=
  (gaussianPeakOfTwo hi htwo).trans (gaussianMargin hi)

end
end Global366
#print axioms Global366.gaussianNonrational
#print axioms Global366.gaussianPeakCap
#print axioms Global366.gaussianPeakOfTwo
#print axioms Global366.gaussianMarkOfTwo
