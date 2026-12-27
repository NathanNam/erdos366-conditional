import RealPlace
import RealLinear

/-! The correction to the primitive rank-two readings is exactly the
negative finite height contribution times the integral of the order. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {v : PPlace K p.val} {t : Test p} {T : Family K}

variable (B : AtPrime p K e n)
theorem mark_correction (hb : RepresentsTest B x y v t) :
    vol p (correction B.rows B.cell) = -(Rsource * logSize p v x y) := by
  have h : (fun u => Real.log p.val * correction B.rows B.cell u) =
      fun u => -logSize p v x y * linearMass p u := by
    funext u
    unfold correction rowTerm linearMass
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm,mark_content B hb, mul_comm]
  rw [vol,← avg_scale,h,avg_scale,linear_Rsource]
  ring

theorem mark_local (hb : RepresentsTest B x y v t) (he : Even n) :
    powerAt B = Orders.J n * (gainAt B - Rsource * logSize p v x y) +
      factor n * Fixed.localContact p + delta p K e/2*squareIntegral n := by
  have h := integrated B.rows B.cell B.weight B.meas B.nonneg he le_rfl
  rw [powerAt,h.combined,mark_correction B hb,sub_eq_add_neg]
  rfl

variable (Y : System K e n)
theorem total_by_prime (hy : RepresentsFamily Y x y T) (he : Even n) (p : Nat.Primes) :
    placesPower Y p = Orders.J n * (placesGain Y p - Rsource * heightAt x y p) +
      factor n * Fixed.localContact p + delta p K e/2*squareIntegral n := by
  unfold placesPower placesGain heightAt
  simp_rw [fun v => mark_local (Y p v) (hy p v) he]
  have h (v : PPlace K p.val) :
      v.place.weight * (Orders.J n * (gainAt (Y p v) - Rsource * logSize p v x y) +
        factor n * Fixed.localContact p + delta p K e/2*squareIntegral n) =
      Orders.J n * (v.place.weight * gainAt (Y p v) - Rsource * (v.place.weight * logSize p v x y)) +
        v.place.weight * (factor n * Fixed.localContact p) +
        v.place.weight * (delta p K e/2*squareIntegral n) := by ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,← sum_mul,← sum_mul,
      sum_weights,one_mul,one_mul]
end
end Global366.RealLocal

#print axioms Global366.RealLocal.mark_correction
#print axioms Global366.RealLocal.mark_local
#print axioms Global366.RealLocal.total_by_prime
