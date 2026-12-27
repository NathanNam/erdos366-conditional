import GainBridge
import GainDiscr
import GainSupport
import DetHeight

/-! Absolute summability of the symmetric pivot totals themselves. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {v : PPlace K p.val} {t : Test p} {T : Family K} {n e : ℕ}

variable (Y : System K (Module.finrank ℚ K) n)

theorem power_hasSum (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (he : Even n) :
    HasSum (placesPower Y)
      (Orders.J n * ((∑' p, sourceGain T p) - Rsource * ∑' p, heightAt x y p) +
       factor n * (∑' p, Fixed.localContact p) + fieldDisc K/2*squareIntegral n) := by
  rw [funext (source_by_prime Y hy ht he)]
  exact ((((gain_summable h ht).hasSum.sub
    ((summable_heightAt h).hasSum.mul_left Rsource)).mul_left (Orders.J n)).add
    (Fixed.all_contacts.summable.hasSum.mul_left (factor n))).add
    (((delta_sum K).div_const 2).mul_right (squareIntegral n))

theorem power_summable (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (he : Even n) :
    Summable (fun p => |placesPower Y p|) :=
  (power_hasSum Y h ht hy he).summable.abs

theorem power_independent {Z : System K (Module.finrank ℚ K) n}
    (ht : Wdata x y T) (hy : RepresentsFamily Y x y T)
    (hz : RepresentsFamily Z x y T) (he : Even n) :
    placesPower Y = placesPower Z :=
  (funext (source_by_prime Y hy ht he)).trans (funext (source_by_prime Z hz ht he)).symm

end
end Global366.GainLink
#check Global366.GainLink.power_hasSum
#print axioms Global366.GainLink.power_hasSum
#print axioms Global366.GainLink.power_summable
#print axioms Global366.GainLink.power_independent
