import RealCells

/-! The two local identities for integrated pivot sums in logarithmic units.
The S sums group all branches at every visit. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {σ : Fin e ≃ Fontaine.Branch p K}
variable {ι : Type} [Fintype ι] (I : ι → Input F K σ d) (c : ℝ → ι) (w : ℝ)


def vol (p : Nat.Primes) (f : ℝ → ℝ) := Real.log p.val * avg p f
def disc (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :=
  Real.log p.val * ord p (discr K : ℂ_[p])
def squareIntegral (n : ℕ) := (n+1:ℝ)*(n:ℝ)^2*Fixed.S + Orders.J n/2*(12/5)

def branchLow (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) (u : ℝ) := branchContact F K σ (low p u)
def branchHigh (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) (n : ℕ) (u : ℝ) := branchContact F K σ (high p u n)

theorem low_good : Good p (branchLow F K σ) :=
  good_const p (fun z => branchContact F K σ (fun i => z.1 i))

theorem high_good (n : ℕ) : Good p (branchHigh F K σ n) :=
  good_const p (fun z => branchContact F K σ (fun i => (n:ℝ)*z.2 i))

variable (hc : ∀ j, MeasurableSet (c ⁻¹' {j})) (he : Even n) (hd : max 2 (3*n) ≤ d)
include hc he hd
theorem integratedA :
    vol p (Aₙ I c w n) = Orders.J n * (vol p (A₁ I c w) - Cprime p/2) +
      (n+1:ℝ)*(n:ℝ)^2*Fixed.localContact p := by
  have h := (all_good I c w hc he hd).1
  have ht : avg p (Aₙ I c w n) = _ := avg_sym (Orders.J n) (n+1:ℝ) h
    (baseC_good p) (powerC_good p n) (fun u hu => real_symmetric _ he hu _)
  rw [vol,vol,ht,← baseC_eq p]
  linear_combination (n+1:ℝ) * powerC_eq p n

theorem integratedS :
    vol p (Sₙ I c w n) =
      Orders.J n * (vol p (S₁ I c w) - vol p (branchLow F K σ)/2) +
        (n+1:ℝ)*vol p (branchHigh F K σ n) := by
  have h := (all_good I c w hc he hd).2.2.1
  have ht : avg p (Sₙ I c w n) = _ := avg_sym (Orders.J n) (n+1:ℝ) h
    (low_good (F:=F) (σ:=σ)) (high_good (F:=F) (σ:=σ) n) (fun u hu => real_branch _ _ he hd hu _)
  unfold vol
  rw [ht]
  ring

theorem integratedBase :
    vol p (S₁ I c w) = (e:ℝ)*vol p (A₁ I c w) + disc p K/2*(12/5) := by
  have h := (all_good I c w hc he hd).1
  have ht : avg p (S₁ I c w) = _ := avg_linear e (ord p (discr K : ℂ_[p])/2)
    h (baseM_good p) (fun u hu => change_base _ _ ((le_max_left ..).trans hd) hu _)
  unfold vol disc
  rw [ht,baseM_eq]
  ring

theorem integratedPower :
    vol p (Sₙ I c w n) = (e:ℝ)*vol p (Aₙ I c w n) + disc p K/2*squareIntegral n := by
  have h := (all_good I c w hc he hd).2.1
  have ht : avg p (Sₙ I c w n) = _ := avg_linear e (ord p (discr K : ℂ_[p])/2)
    h (powerM_good p n) (fun u hu => change_power _ _ he ((le_max_right ..).trans hd) hu _)
  unfold vol disc squareIntegral
  rw [ht,powerM_eq]
  ring

end
end Global366.RealLocal

#print axioms Global366.RealLocal.integratedA
#print axioms Global366.RealLocal.integratedS
#print axioms Global366.RealLocal.integratedBase
#print axioms Global366.RealLocal.integratedPower
