import GainBandsCore
import SlotProfile

/-! The first three multiplicities determine all eight levels. The pointwise
count identity uses the actual list of row visits at the reciprocal variable. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {f : ℝ → ℝ} {F : Fontaine p} {J : F.A → ℝ → Prop}
  {L : List (Fin 8)} {w a b r : ℝ}

theorem inv_level (p : Nat.Primes) (r : ℝ) (i : Fin 8) :
    levels p (1/r) i = orderAt (r/(p.val:ℝ)^i.val) := by
  rw [levels, one_div, one_div, mul_inv_rev, inv_inv, div_eq_mul_inv]

theorem count_of_slots (hr : r ≤ 1) (hl : ∀ i : Fin 8, 3 ≤ i.val → L.count i = 0)
    (h : slots p r = (L.count 0, L.count 1, L.count 2)) :
    ∀ i, L.count i = levels p (1/r) i := by
  obtain ⟨h0, h1, h2⟩ := (show orderAt r = L.count 0 ∧
      orderAt (r/p.val) = L.count 1 ∧ orderAt (r/(p.val:ℝ)^2) = L.count 2 by
    simpa only [slots, Prod.mk.injEq] using h)
  intro i
  rw [inv_level]
  by_cases hi : 3 ≤ i.val
  · rw [hl i hi, no_later_slot p hr hi]
  have hor : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hor with rfl|rfl|rfl
  · simpa using h0.symm
  · simpa using h1.symm
  · exact h2.symm

theorem zero_levels (hp : 5 ≤ p.val) (hr : r ≤ 1/5) :
    ∀ i, levels p (1/r) i = 0 := by
  have h1 : r ≤ 1 := hr.trans (by norm_num)
  have h : slots p r = (0, 0, 0) := by
    rw [slots_large p hp h1, orderAt, ite_eq_left hr]
  intro i
  exact (count_of_slots (L := []) h1 (by simp) h i).symm

theorem cell_inv (h : BandEq F J w f L) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hl : ∀ i : Fin 8, 3 ≤ i.val → L.count i = 0)
    (hs : ∀ r ∈ Ioo a b, slots p r = (L.count 0, L.count 1, L.count 2)) :
    (∫ r in a..b, f (1/r)) = cell F J w a b := by
  rw [cell, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hr' := hr.2.le.trans hb
  exact h a b ha hab r hr hr' (count_of_slots hr' hl (hs r hr))

#print axioms inv_level
#print axioms count_of_slots
#print axioms zero_levels
#print axioms cell_inv
end
end Global366.GainLink
