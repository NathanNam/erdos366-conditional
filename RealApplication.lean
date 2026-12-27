import RealHeight
import RealMark

/-! Instantiate the integrated calculation at every place of a fitted
one-mark family. The gain used here is defined by primitive list readings.
Its identification with the earlier direct and back tests remains separate. -/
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

theorem test_exists (h : Fits t (atPlace p v x) (atPlace p v y)) (n : ℕ) :
    ∃ B : AtPrime p K (Module.finrank ℚ K) n, RepresentsTest B x y v t := by
  obtain ⟨I,A,ha,hI⟩ := mark_input (branches p K) h (max 2 (3*n))
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  let B : AtPrime p K (Module.finrank ℚ K) n :=
    ⟨prism p,branches p K,1,fun _ => I,fun _ => 0,
      fun j => measurable_const (measurableSet_singleton j),t.w * Real.log p.val,
        mul_nonneg h.2.1 (Real.log_pos hp).le⟩
  exact ⟨B,rfl,rfl,A,ha,fun _ => hI⟩

theorem family_exists (h : Wdata x y T) (n : ℕ) :
    ∃ Y : System K (Module.finrank ℚ K) n, RepresentsFamily Y x y T := by
  choose Y hY using fun p v => test_exists (h.1 p v) n
  exact ⟨Y,hY⟩

def remainder (Y : System K e n) (x y : K) (p : Nat.Primes) :=
  placesPower Y p - Orders.J n * (placesGain Y p - Rsource * heightAt x y p) -
    delta p K e/2*squareIntegral n

variable (Y : System K e n)
theorem remainders (hy : RepresentsFamily Y x y T) (he : Even n) :
    remainder Y x y = weighted Y := by
  funext p
  rw [remainder,total_by_prime Y hy he,weighted_eq Y he]
  ring

def traceTerm (Y : System K e n) (x y : K) :=
  (factor n * (Fixed.intervalA + Fixed.intervalB * Fixed.intervalR) -
    ∑' p, remainder Y x y p) / Orders.J n

theorem for_mark (h : Wdata x y T) (hn : 0 < n) (he : Even n) :
    ∃ Y : System K (Module.finrank ℚ K) n, RepresentsFamily Y x y T ∧
      (∀ p, placesPower Y p = Orders.J n * (placesGain Y p - Rsource * heightAt x y p) +
        factor n * Fixed.localContact p +
        delta p K (Module.finrank ℚ K)/2*squareIntegral n) ∧
      HasSum (remainder Y x y) (factor n * ∑' p, Fixed.localContact p) ∧
      traceTerm Y x y = factor n/Orders.J n * Fixed.WQ ∧
      ∀ disp res gamma met : ℝ,
        disp + res + gamma + met ≤ 0.027165 * (Module.finrank ℚ K * Orders.J n) →
        traceTerm Y x y + (disp + res + gamma + met)/(Module.finrank ℚ K*Orders.J n) < 0.051 := by
  obtain ⟨U,hU⟩ := family_exists h n
  have ht : traceTerm U x y = mean U := by rw [traceTerm,remainders U hU he,mean]
  refine ⟨U,hU,total_by_prime U hU he,?_,ht.trans (mean_eq U he),?_⟩
  · rw [remainders U hU he]
    exact weighted_sum U he
  · intro a b c d hd
    rw [ht]
    exact budget U hn he Module.finrank_pos hd

end
end Global366.RealLocal

#print axioms Global366.RealLocal.family_exists
#check Global366.RealLocal.for_mark
#print axioms Global366.RealLocal.for_mark
