import GainBandsInv
import GainBandsSlots

/-! Exact integration of the six shifted words. Primes 2 and 3 have
different interior breaks. For p ≥ 5 the interval below 1/5 has no visits.
No endpoint compatibility between neighboring curves is used. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes}
variable (F : Fontaine p) (s : ℂ_[p]) (w : ℝ) (f : ℝ → ℝ)

theorem bands_two (hp : p.val = 2) (hf : RealLocal.Good p f)
    (h21 : BandEq F (J21 F s) w f [0,0,1])
    (h22 : BandEq F (J22 F s) w f [0,0,1,1])
    (h121 : BandEq F (J121 F s) w f [0,1,1,2]) :
    RealLocal.avg p f = direct F s w := by
  obtain ⟨he, hi⟩ := reciprocal hf
  rw [hp, Nat.cast_ofNat] at he hi
  rw [direct, ite_eq_left hp, he,
      divide_three (b := 8/15) (c := 4/5) hi (by norm_num) (by norm_num) (by norm_num)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine cell_inv h21 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_two p hp hr.1 (by linarith [hr.2]), ite_eq_left hr.2.le]
    rfl
  · refine cell_inv h22 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_two p hp (by linarith [hr.1]) (by linarith [hr.2]),
      ite_eq_right (not_le.mpr hr.1), ite_eq_left hr.2.le]
    rfl
  · refine cell_inv h121 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_two p hp (by linarith [hr.1]) hr.2.le,
      ite_eq_right (show ¬ r ≤ 8/15 by linarith [hr.1]), ite_eq_right (not_le.mpr hr.1)]
    rfl

theorem bands_three (hp : p.val = 3) (hf : RealLocal.Good p f)
    (h2 : BandEq F (J2 F s) w f [0,0])
    (h21 : BandEq F (J21 F s) w f [0,0,1])
    (h12 : BandEq F (J12 F s) w f [0,1,1]) :
    RealLocal.avg p f = direct F s w := by
  obtain ⟨he, hi⟩ := reciprocal hf
  rw [hp, Nat.cast_ofNat] at he hi
  rw [direct, ite_eq_right (show p.val ≠ 2 by omega), ite_eq_left hp, he,
      divide_three (b := 3/5) (c := 4/5) hi (by norm_num) (by norm_num) (by norm_num)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine cell_inv h2 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_three p hp hr.1 (by linarith [hr.2]), ite_eq_left hr.2.le]
    rfl
  · refine cell_inv h21 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_three p hp (by linarith [hr.1]) (by linarith [hr.2]),
      ite_eq_right (not_le.mpr hr.1), ite_eq_left hr.2.le]
    rfl
  · refine cell_inv h12 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_three p hp (by linarith [hr.1]) hr.2.le,
      ite_eq_right (show ¬ r ≤ 3/5 by linarith [hr.1]), ite_eq_right (not_le.mpr hr.1)]
    rfl

theorem bands_large (hp : 5 ≤ p.val) (hf : RealLocal.Good p f)
    (h0 : ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ i, levels p (1/r) i = 0) → f (1/r) = 0)
    (h1 : BandEq F (J1 F s) w f [0]) (h2 : BandEq F (J2 F s) w f [0,0]) :
    RealLocal.avg p f = direct F s w := by
  obtain ⟨he, hi⟩ := reciprocal hf
  have hle : 1/(p.val:ℝ) ≤ 1/5 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hp' : 0 < 1/(p.val:ℝ) := one_div_pos.mpr (zero_lt_one.trans (Read366.pgt p))
  have hz (r : ℝ) (hr : r ∈ Ioo (1/(p.val:ℝ)) (1/5)) : f (1/r) = 0 :=
    h0 r (hp'.trans hr.1) (hr.2.le.trans (by norm_num)) (zero_levels hp hr.2.le)
  have ht := hi.mono_set (Ioc_subset_Ioc hle le_rfl)
  rw [direct, ite_eq_right (show p.val ≠ 2 by omega), ite_eq_right (show p.val ≠ 3 by omega),
      he, remove_zero hi hle (by norm_num) hz,
      divide_three (b := 4/15) (c := 4/5) ht (by norm_num) (by norm_num) (by norm_num)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine cell_inv h1 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_large p hp (by linarith [hr.2]), orderAt,
      ite_eq_right (not_le.mpr hr.1), ite_eq_left hr.2.le]
    rfl
  · refine cell_inv h2 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_large p hp (by linarith [hr.2]), orderAt,
      ite_eq_right (show ¬ r ≤ 1/5 by linarith [hr.1]),
      ite_eq_right (not_le.mpr hr.1), ite_eq_left hr.2.le]
    rfl
  · refine cell_inv h1 (by norm_num) (by norm_num) (by norm_num) (by decide) ?_
    intro r hr
    rw [slots_large p hp hr.2.le, orderAt,
      ite_eq_right (show ¬ r ≤ 1/5 by linarith [hr.1]),
      ite_eq_right (show ¬ r ≤ 4/15 by linarith [hr.1]),
      ite_eq_right (not_le.mpr hr.1), ite_eq_left hr.2.le]
    rfl

theorem bands (hf : RealLocal.Good p f)
    (h0 : ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ i, levels p (1/r) i = 0) → f (1/r) = 0)
    (h1 : BandEq F (J1 F s) w f [0])
    (h2 : BandEq F (J2 F s) w f [0,0])
    (h21 : BandEq F (J21 F s) w f [0,0,1])
    (h22 : BandEq F (J22 F s) w f [0,0,1,1])
    (h12 : BandEq F (J12 F s) w f [0,1,1])
    (h121 : BandEq F (J121 F s) w f [0,1,1,2]) :
    RealLocal.avg p f = direct F s w := by
  by_cases htwo : p.val = 2
  · exact bands_two F s w f htwo hf h21 h22 h121
  by_cases hthree : p.val = 3
  · exact bands_three F s w f hthree hf h2 h21 h12
  exact bands_large F s w f (p.prop.five_le_of_ne_two_of_ne_three htwo hthree) hf h0 h1 h2

#print axioms bands_two
#print axioms bands_three
#print axioms bands_large
#print axioms bands
end
end Global366.GainLink
