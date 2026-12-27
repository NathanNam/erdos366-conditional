import RealFinal
import BriefSource
import Degrees

/-! Summation of the already combined local expressions.
No convergence of the individual height or volume series is presumed. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

structure AtPrime (p : Nat.Primes) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (e n : ℕ) where
  ring : Fontaine p
  branches : Fin e ≃ Fontaine.Branch p K
  count : ℕ
  rows : Fin count → Input ring K branches (max 2 (3*n))
  cell : ℝ → Fin count
  meas : ∀ j, MeasurableSet (cell ⁻¹' {j})
  weight : ℝ
  nonneg : 0 ≤ weight

def residual (T : AtPrime p K e n) :=
  vol p (Sₙ T.rows T.cell T.weight n) / e -
    Orders.J n * (G T.rows T.cell T.weight + vol p (correction T.rows T.cell)) -
      delta p K e/2*squareIntegral n

def factor (n : ℕ) : ℝ := (n+1:ℝ)*(n:ℝ)^2

theorem residual_eq (T : AtPrime p K e n) (he : Even n) :
    residual T = factor n * Fixed.localContact p := by
  have h := integrated T.rows T.cell T.weight T.meas T.nonneg he le_rfl
  rw [residual,h.combined,factor]
  ring

abbrev System (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (e n : ℕ) :=
  ∀ p : Nat.Primes, PPlace K p.val → AtPrime p K e n

variable (T : System K e n)

def weighted (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight * residual (T p v)

theorem weighted_eq (he : Even n) (p : Nat.Primes) :
    weighted T p = factor n * Fixed.localContact p := by
  unfold weighted
  simp_rw [fun v => residual_eq (T p v) he]
  rw [← sum_mul,sum_weights,one_mul]

theorem weighted_sum (he : Even n) :
    HasSum (weighted T) (factor n * ∑' p, Fixed.localContact p) := by
  rw [show weighted T = fun p => factor n * Fixed.localContact p from funext (weighted_eq T he)]
  exact Fixed.all_contacts.summable.hasSum.mul_left _

def mean (T : System K e n) :=
  (factor n * (Fixed.intervalA + Fixed.intervalB * Fixed.intervalR) -
    ∑' p, weighted T p) / Orders.J n

theorem mean_eq (he : Even n) :
    mean T = factor n/Orders.J n * Fixed.WQ := by
  rw [mean,(weighted_sum T he).tsum_eq,Fixed.WQ]
  ring

theorem budget (hn : 0 < n) (he : Even n) (hdeg : 0 < e)
    {disp res gamma met : ℝ}
    (herr : disp + res + gamma + met ≤ 0.027165 * (e * Orders.J n)) :
    mean T + (disp + res + gamma + met)/(e*Orders.J n) < 0.051 := by
  rw [mean_eq T he,factor]
  exact Fixed.source_budget hn hdeg herr

end
end Global366.RealLocal

#print axioms Global366.RealLocal.weighted_sum
#print axioms Global366.RealLocal.mean_eq
#check Global366.RealLocal.budget
#print axioms Global366.RealLocal.budget
