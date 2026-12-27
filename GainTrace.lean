import RealLinear
import BriefSource

/-! Linear averages in the common positive-frequency interval [1,192).
The trace has 191 half-open unit cells. The original three-band profile
has shorter support, so extending its upper endpoint adds zero. -/
namespace Global366.GainLink
open MeasureTheory Finset RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem profileIntegrable {g : ℝ → ℝ} (hg : Adapted g) :
    IntegrableOn (fun u => g u / u^2) (Set.Ico (1:ℝ) 192) := by
  have hm : Measurable (fun u => g u / u^2) := hg.meas.div (measurable_id.pow_const 2)
  apply IntegrableOn.of_bound measure_Ico_lt_top hm.aestronglyMeasurable 2
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  rw [norm_div, Real.norm_of_nonneg (sq_nonneg _)]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hu.1)).trans (hg.bd u)

theorem traceIntegrable :
    IntegrableOn (fun u => traceProfile u / u^2) (Set.Ico (1:ℝ) 192) :=
  profileIntegrable trace_adapted

theorem orderIntegrable :
    IntegrableOn (fun u => orderProfile u / u^2) (Set.Ico (1:ℝ) 192) :=
  profileIntegrable order_adapted

theorem orderIntegral :
    (∫ u in Set.Ico (1:ℝ) 192, orderProfile u / u^2) = Rsource := by
  have h : (∫ z in Set.Ioi (0:ℝ), orderProfile z / z^2) =
      ∫ u in Set.Ico (1:ℝ) 192, orderProfile u / u^2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro u hu
      exact zero_lt_one.trans_le hu.1
    intro u hu
    have hz : orderProfile u = 0 := by
      by_contra hn
      exact hu.2 (order_adapted.supp u hu.1 hn)
    rw [hz, zero_div]
  rw [← h, order_linear_integral, Rsource_eq]
  norm_num [Profile366.mass]

theorem traceCell (j : ℕ) (hj : 1 ≤ j) (hu : j < 192) :
    IntegrableOn (fun u => traceProfile u / u^2) (Set.Ico (j:ℝ) (j+1)) ∧
    (∫ u in Set.Ico (j:ℝ) (j+1), traceProfile u / u^2) =
      (PrimeTrace.d j:ℝ) / ((j:ℝ)*(j+1)) := by
  have he : Set.EqOn (fun u => traceProfile u / u^2)
      (fun u => (PrimeTrace.d j:ℝ) / u^2) (Set.Ico (j:ℝ) (j+1)) := by
    intro u h
    simp only [traceProfile, Fixed.cut_cell j u hj hu h.1 h.2, Int.cast_natCast]
  rw [integrableOn_congr_fun he measurableSet_Ico, setIntegral_congr_fun measurableSet_Ico he]
  exact Fixed.length_cell _ j hj

theorem traceIntegral :
    (∫ u in Set.Ico (1:ℝ) 192, traceProfile u / u^2) = Fixed.intervalR := by
  rw [Fixed.cutoff_sum _ (fun j hj hu => (traceCell j hj hu).1), Fixed.intervalR_eq,
    Fixed.cellR, Fixed.cellSum]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_range.mp hm
  rw [(traceCell (m+1) (by omega) (by omega)).2, Fixed.value, Fixed.x, Fixed.x]
  push_cast
  field_simp
  ring

#print axioms profileIntegrable
#print axioms traceIntegrable
#print axioms orderIntegrable
#print axioms orderIntegral
#print axioms traceCell
#print axioms traceIntegral
end
end Global366.GainLink
