import GainBandsCore

/-! Inversion takes the weighted average over [1,p) to ordinary integration
over (1/p,1). The change of variables is valid for integrable functions,
without any continuity assumption at the interior breaks or endpoints. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {f : ℝ → ℝ}

theorem inv_image (p : Nat.Primes) :
    (fun x : ℝ => x⁻¹) '' Ioo 1 (p.val:ℝ) = Ioo (1/(p.val:ℝ)) 1 := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  rw [one_div]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := zero_lt_one.trans hx.1
    refine ⟨(inv_lt_inv₀ hp h).mpr hx.2, ?_⟩
    simpa using (inv_lt_inv₀ h zero_lt_one).mpr hx.1
  · intro hy
    have h := (inv_pos.mpr hp).trans hy.1
    refine ⟨y⁻¹, ⟨?_,?_⟩, inv_inv y⟩
    · simpa using (inv_lt_inv₀ zero_lt_one h).mpr hy.2
    · simpa using (inv_lt_inv₀ h (inv_pos.mpr hp)).mpr hy.1

theorem reciprocal (hf : RealLocal.Good p f) :
    RealLocal.avg p f = (∫ r in (1/(p.val:ℝ))..1, f (1/r)) ∧
    IntegrableOn (fun r => f (1/r)) (Ioc (1/(p.val:ℝ)) 1) := by
  have hp : 1/(p.val:ℝ) ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (Read366.pgt p).le).trans (by norm_num)
  have hd : ∀ x ∈ Ioo 1 (p.val:ℝ),
      HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x^2)⁻¹) (Ioo 1 (p.val:ℝ)) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx.1).ne').hasDerivWithinAt
  have hi : InjOn (fun x : ℝ => x⁻¹) (Ioo 1 (p.val:ℝ)) := inv_injective.injOn
  have he (x : ℝ) : |-(x^2)⁻¹| • f (1/x⁻¹) = f x / x^2 := by
    rw [abs_neg, abs_inv, abs_of_nonneg (sq_nonneg x), one_div, inv_inv, smul_eq_mul,
      mul_comm, div_eq_mul_inv]
  constructor
  · rw [RealLocal.avg, integral_Ico_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hp, integral_Ioc_eq_integral_Ioo, ← inv_image p,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
    exact setIntegral_congr_fun measurableSet_Ioo (fun x _ => (he x).symm)
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← inv_image p,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hi]
    simp_rw [he]
    exact IntegrableOn.mono_set hf Ioo_subset_Ico_self

theorem divide_three {g : ℝ → ℝ} {a b c d : ℝ}
    (hg : IntegrableOn g (Ioc a d)) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ r in a..d, g r) = (∫ r in a..b, g r) + (∫ r in b..c, g r) +
      (∫ r in c..d, g r) := by
  have h {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ d) :
      IntervalIntegrable g volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      (hg.mono_set (Ioc_subset_Ioc hx hy))
  rw [intervalIntegral.integral_add_adjacent_intervals (h le_rfl hab (hbc.trans hcd))
      (h hab hbc hcd),
      intervalIntegral.integral_add_adjacent_intervals (h le_rfl (hab.trans hbc) hcd)
      (h (hab.trans hbc) hcd le_rfl)]

theorem remove_zero {g : ℝ → ℝ} {a b c : ℝ}
    (hg : IntegrableOn g (Ioc a c)) (hab : a ≤ b) (hbc : b ≤ c)
    (hz : ∀ r ∈ Ioo a b, g r = 0) :
    (∫ r in a..c, g r) = ∫ r in b..c, g r := by
  have he : (∫ r in a..b, g r) = 0 := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ)) hz]
    simp
  rw [divide_three hg hab le_rfl hbc, he]
  simp

#print axioms inv_image
#print axioms reciprocal
#print axioms divide_three
#print axioms remove_zero
end
end Global366.GainLink
