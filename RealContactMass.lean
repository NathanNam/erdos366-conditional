import RealContactOrder

/-! The equal-shift term is the square mass of the profile. -/
namespace Global366.RealLocal
open MeasureTheory Finset SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem mass_unfold (p : Nat.Primes) {f : ℝ → ℝ} (hf : Adapted f) :
    (∫ u in Set.Ico (1:ℝ) p.val,
      Change.mass p (fun i => f ((p.val:ℝ)^i.val*u)) / u^2) =
    ∫ z in Set.Ioi (0:ℝ), pair f 1 z := by
  have hh (j : ℕ) : IntegrableOn
      (fun u => (p.val:ℝ)^j * pair f 1 ((p.val:ℝ)^j * u)) (Set.Ico (1:ℝ) p.val) :=
    pair_scaled_int hf _ (one_le_pow₀ (Read366.pgt p).le) _
  rw [← pair_sum p hf 1,← integral_finsetSum (range 8) (fun j _ => hh j)]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  have hu' := zero_lt_one.trans_le hu.1
  have hp := zero_lt_one.trans (Read366.pgt p)
  dsimp only
  rw [Change.mass,sum_div,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [pair,div_one]
  field_simp

theorem unit_trace : Fixed.dilate 1 = Fixed.S := by
  have he : Fixed.dilate 1 = ∫ u in Set.Ico (1:ℝ) 192, Fixed.integrand 1 u := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro u hu
      exact zero_lt_one.trans_le hu.1
    intro u hu
    have hz : Trace.cut 192 u = 0 := by
      by_contra h
      exact hu.2 (Trace.cut_support h)
    simp [Fixed.integrand,hz]
  rw [he,Fixed.cutoff_sum _ (fun j hj hu => (Fixed.dilate_cell j 1 hj hu le_rfl).1),Fixed.S]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [(Fixed.dilate_cell (j+1) 1 (by omega) (by omega) le_rfl).2,Fixed.massTerm,
    Nat.div_one,pow_two]

theorem trace_mass (p : Nat.Primes) :
    (∫ u in Set.Ico (1:ℝ) p.val,
      Change.mass p (fun i => (traceLevels p u i:ℝ)) / u^2) = Fixed.S := by
  simp_rw [trace_real]
  rw [mass_unfold p trace_adapted,← unit_trace]
  simp only [pair,traceProfile,Fixed.dilate,Fixed.integrand,Nat.cast_one]

theorem order_mass (p : Nat.Primes) :
    (∫ u in Set.Ico (1:ℝ) p.val,
      Change.mass p (Change.low p u) / u^2) = 12/5 := by
  unfold Change.low levels
  change (∫ u in Set.Ico (1:ℝ) p.val,
    Change.mass p (fun i => orderProfile ((p.val:ℝ)^i.val*u)) / u^2) = _
  rw [mass_unfold p order_adapted,order_dilation zero_lt_one]
  norm_num [Spectral93.dilation,Spectral93.overlap,min_def,max_def]

end
end Global366.RealLocal
#print axioms Global366.RealLocal.trace_mass
#print axioms Global366.RealLocal.order_mass
