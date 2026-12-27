import GainInfinity
import GainBridge

/-! The square mass of the symmetric profile, integrated over the same
frequency interval as the archimedean terms. The equal-shift pair
integrals already compute both squared profiles. -/
namespace Global366.GainLink
open MeasureTheory Finset RealLocal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem pair_unit_cutoff {f : ℝ → ℝ} (hf : Adapted f) :
    (∫ u in Set.Ico (1:ℝ) 192, pair f 1 u) = ∫ u in Set.Ioi (0:ℝ), pair f 1 u := by
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro u hu
    exact zero_lt_one.trans_le hu.1
  · intro u hu
    have hz : f u = 0 := by
      by_contra hn
      exact hu.2 (hf.supp u hu.1 hn)
    rw [pair,hz,zero_mul,zero_div]

theorem trace_square_integral :
    (∫ u in Set.Ico (1:ℝ) 192, pair traceProfile 1 u) = Fixed.S := by
  rw [pair_unit_cutoff trace_adapted,← unit_trace]
  simp only [pair,traceProfile,Fixed.dilate,Fixed.integrand,Nat.cast_one]

theorem order_square_integral :
    (∫ u in Set.Ico (1:ℝ) 192, pair orderProfile 1 u) = 12/5 := by
  rw [pair_unit_cutoff order_adapted,order_dilation zero_lt_one]
  norm_num [Spectral93.dilation,Spectral93.overlap,min_def,max_def]

def weightedSquares (n : ℕ) (u : ℝ) :=
  (∑ i : Fin (n+1), (Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i.val : ℝ)^2) /
    u^2

variable {n : ℕ}

theorem weightedSquares_eq (he : Even n) :
    Set.EqOn (weightedSquares n) (fun u =>
      ((n+1:ℝ)*(n:ℝ)^2) * pair traceProfile 1 u +
      (Orders.J n/2) * pair orderProfile 1 u) (Set.Ico (1:ℝ) 192) := by
  intro u hu
  have hu' := zero_lt_one.trans_le hu.1
  unfold weightedSquares
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i : ℝ)^2) (n+1)]
  simp_rw [Orders.trace_order (by norm_num : (5:ℝ) ≤ 192) hu' he]
  rw [Orders.order_squares]
  simp only [pair,traceProfile,orderProfile,div_one]
  ring

theorem squares_integrable (he : Even n) :
    IntegrableOn (weightedSquares n) (Set.Ico (1:ℝ) 192) := by
  rw [integrableOn_congr_fun (weightedSquares_eq he) measurableSet_Ico]
  exact ((pair_int trace_adapted 1 le_rfl 192).const_mul _).add
    ((pair_int order_adapted 1 le_rfl 192).const_mul _)

theorem squares_integral (he : Even n) :
    (∫ u in Set.Ico (1:ℝ) 192, weightedSquares n u) = RealLocal.squareIntegral n := by
  rw [setIntegral_congr_fun measurableSet_Ico (weightedSquares_eq he),
    integral_add ((pair_int trace_adapted 1 le_rfl 192).const_mul _)
      ((pair_int order_adapted 1 le_rfl 192).const_mul _),
    integral_const_mul,integral_const_mul,trace_square_integral,order_square_integral]
  rfl

end
end Global366.GainLink
#print axioms Global366.GainLink.pair_unit_cutoff
#print axioms Global366.GainLink.trace_square_integral
#print axioms Global366.GainLink.order_square_integral
#print axioms Global366.GainLink.weightedSquares_eq
#print axioms Global366.GainLink.squares_integrable
#print axioms Global366.GainLink.squares_integral
