import RealContactMass
import RealAverage

/-! Exact averages of the ordinary contacts and of the discriminant coefficients
for the base and symmetric-power profiles. -/
namespace Global366.RealLocal
open SymStep Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def baseC (p : Nat.Primes) (u : ℝ) := (fontaineData p 8).C (Change.low p u)
def powerC (p : Nat.Primes) (n : ℕ) (u : ℝ) := (fontaineData p 8).C (Change.high p u n)
def baseM (p : Nat.Primes) (u : ℝ) := Change.mass p (Change.low p u)
def powerM (p : Nat.Primes) (n : ℕ) (u : ℝ) := Change.squares p u n

theorem baseC_good (p : Nat.Primes) : Good p (baseC p) := by
  unfold Good baseC
  exact order_integrable p

theorem powerC_good (p : Nat.Primes) (n : ℕ) : Good p (powerC p n) := by
  have h := good_const p (fun z => (fontaineData p 8).C (fun i => (n:ℝ) * z.2 i))
  unfold pattern at h
  unfold powerC Change.high
  exact h

theorem baseC_eq (p : Nat.Primes) : Real.log p.val * avg p (baseC p) = Cprime p := by
  unfold avg baseC
  exact order_unfold p

theorem powerC_eq (p : Nat.Primes) (n : ℕ) :
    Real.log p.val * avg p (powerC p n) = (n:ℝ)^2 * Fixed.localContact p := by
  have he : powerC p n = fun u =>
      (n:ℝ)^2 * (fontaineData p 8).C (fun i => (traceLevels p u i:ℝ)) := by
    funext u
    unfold powerC Change.high
    exact (fontaineData p 8).C_scale (fun i => traceLevels p u i) n
  rw [he,avg_scale,mul_left_comm,avg,trace_unfold]

theorem baseM_good (p : Nat.Primes) : Good p (baseM p) := by
  have h := good_const p (fun z => Change.mass p (fun i => (z.1 i : ℝ)))
  unfold pattern at h
  unfold baseM Change.low
  exact h

theorem powerM_good (p : Nat.Primes) (n : ℕ) : Good p (powerM p n) := by
  have h := good_const p (fun z => ∑ i : Fin 8, (1/(p.val:ℝ)^i.val) *
    ((n+1:ℝ)*((n:ℝ)*z.2 i)^2 + Orders.J n*(z.1 i:ℝ)^2/2))
  unfold pattern at h
  unfold powerM Change.squares
  exact h

theorem baseM_eq (p : Nat.Primes) : avg p (baseM p) = 12/5 := by
  unfold avg baseM
  exact order_mass p

theorem powerM_eq (p : Nat.Primes) (n : ℕ) :
    avg p (powerM p n) = (n+1:ℝ)*(n:ℝ)^2*Fixed.S + Orders.J n/2*(12/5) := by
  let m (u : ℝ) := Change.mass p (fun i => (traceLevels p u i:ℝ))
  have hm : Good p m := by
    have h := good_const p (fun z => Change.mass p (fun i => (z.2 i : ℝ)))
    unfold pattern at h
    exact h
  have ha : avg p m = Fixed.S := trace_mass p
  have he (u : ℝ) (_ : 1 ≤ u) :
      powerM p n u = (n+1:ℝ)*(n:ℝ)^2*m u + Orders.J n/2*baseM p u := by
    unfold powerM Change.squares baseM Change.low m Change.mass
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [avg_linear ((n+1:ℝ)*(n:ℝ)^2) (Orders.J n/2) hm (baseM_good p) he,ha,baseM_eq]

end
end Global366.RealLocal
#print axioms Global366.RealLocal.baseC_good
#print axioms Global366.RealLocal.powerC_good
#print axioms Global366.RealLocal.baseC_eq
#print axioms Global366.RealLocal.powerC_eq
#print axioms Global366.RealLocal.baseM_good
#print axioms Global366.RealLocal.powerM_good
#print axioms Global366.RealLocal.baseM_eq
#print axioms Global366.RealLocal.powerM_eq
