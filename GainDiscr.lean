import RealApplication
import DetHeight

/-! The local discriminant terms sum to the logarithm of the root
discriminant. We use the product formula over the rational numbers,
since the discriminant itself is an integer. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal Finset
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def fieldDisc (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K

theorem integer_sum (n : ℤ) :
    HasSum (fun p : Nat.Primes => Real.log p.val * ord p (n : ℂ_[p]))
      (Real.log |(n:ℝ)|) := by
  have hf (p : Nat.Primes) :
      -(∑ v : PPlace ℚ p.val, v.place.weight * Real.log (v.val.abv (n : ℚ))) =
        Real.log p.val * ord p (n : ℂ_[p]) := by
    have he (v : PPlace ℚ p.val) : v.val.abv (n : ℚ) = ‖(n : ℂ_[p])‖ := by
      rw [← norm_atPlace p v,map_intCast]
    simp only [he,← Finset.sum_mul,sum_weights,one_mul]
    rw [mul_comm,ord_units]
  have h := (hasSum_finite_log (n:ℚ)).neg
  simpa only [hf,neg_neg,map_intCast,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    Finset.sum_const,Finset.card_univ,AlgHom.card,nsmul_eq_mul,Module.finrank_self,
    Nat.cast_one,one_mul,div_one] using h

theorem delta_sum (K : Type) [Field K] [NumberField K] :
    HasSum (fun p : Nat.Primes => RealLocal.delta p K (Module.finrank ℚ K)) (fieldDisc K) :=
  (integer_sum (NumberField.discr K)).div_const (Module.finrank ℚ K : ℝ)

end
end Global366.GainLink
#print axioms Global366.GainLink.integer_sum
#print axioms Global366.GainLink.delta_sum
