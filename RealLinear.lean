import RealCoefficients

/-! The linear coefficient of a common change of denominator.
We apply the existing square-mass unfolding to the square root of the
nonnegative order profile. The three remaining bands integrate exactly. -/
namespace Global366.RealLocal
open MeasureTheory Finset SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def linearMass (p : Nat.Primes) (u : ℝ) : ℝ :=
  ∑ i : Fin 8, 1/(p.val:ℝ)^i.val * (levels p u i:ℝ)

theorem linear_good (p : Nat.Primes) : Good p (linearMass p) := by
  exact good_const p (fun a => ∑ i : Fin 8, 1/(p.val:ℝ)^i.val * (a.1 i:ℝ))

theorem sqrt_order_adapted : Adapted (fun z => Real.sqrt (orderProfile z)) := by
  constructor
  · exact Real.continuous_sqrt.measurable.comp order_adapted.meas
  · intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_le_iff).mpr
    have h := le_trans (le_abs_self (orderProfile z)) (order_adapted.bd z)
    exact ⟨by norm_num, h.trans (by norm_num)⟩
  · intro z hz hn
    apply order_adapted.supp z hz
    intro h
    exact hn (by rw [h, Real.sqrt_zero])

theorem order_linear_integral :
    (∫ z in Set.Ioi (0:ℝ), orderProfile z / z^2) = 4/3 := by
  let t (i : Fin 3) (z : ℝ) := multiplicity i * kernel (leftBound i) (rightBound i) z
  have ht (i : Fin 3) : IntegrableOn (t i) (Set.Ioi 0) :=
    (kernel_int (band_pos i).1 (band_pos i).2).const_mul _
  have he (z : ℝ) : orderProfile z / z^2 = ∑ i, t i z := by
    rw [orderProfile, order_bands, sum_div]
    exact sum_congr rfl (fun i _ => mul_div_assoc _ _ _)
  have hi (i : Fin 3) : (∫ z in Set.Ioi (0:ℝ), t i z) =
      multiplicity i * max 0 (rightBound i - leftBound i) := by
    unfold t
    rw [integral_const_mul, kernel_integral (band_pos i).1 (band_pos i).2]
  simp_rw [he]
  rw [integral_finsetSum univ (fun i _ => ht i)]
  simp_rw [hi]
  norm_num [Fin.sum_univ_three, multiplicity, leftBound, rightBound, max_def]

theorem linear_eq (p : Nat.Primes) : avg p (linearMass p) = 4/3 := by
  have hnonneg (z : ℝ) : 0 ≤ orderProfile z := Nat.cast_nonneg _
  have he (u : ℝ) : linearMass p u =
      Change.mass p (fun i => Real.sqrt (orderProfile ((p.val:ℝ)^i.val*u))) := by
    simp only [Change.mass, Real.sq_sqrt (hnonneg _)]
    rfl
  have hp (z : ℝ) : pair (fun x => Real.sqrt (orderProfile x)) 1 z =
      orderProfile z / z^2 := by
    rw [pair, div_one, ← sq, Real.sq_sqrt (hnonneg _)]
  unfold avg
  simp_rw [he]
  rw [mass_unfold p sqrt_order_adapted]
  simp_rw [hp]
  exact order_linear_integral

theorem linear_Rsource (p : Nat.Primes) : avg p (linearMass p) = Rsource := by
  rw [linear_eq, Rsource_eq]
  norm_num [Profile366.mass]

#print axioms linear_good
#print axioms sqrt_order_adapted
#print axioms order_linear_integral
#print axioms linear_eq
#print axioms linear_Rsource
end
end Global366.RealLocal
