import GainIdentify

/-! Equality with the gain in the earlier stable comparison. This includes
tests using the alternative zero-weight readings at two and three. -/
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


theorem gainAt_eq {B : AtPrime p K e n} (hb : RepresentsTest B x y v t)
    (ht : Fits t (atPlace p v x) (atPlace p v y)) :
    gainAt B = D t * Real.log p.val - Cprime p/2 := by
  obtain ⟨hr,hw,a,ha,hI⟩ := hb
  have h (j) : ChartRow (B.rows j).generator (B.rows j).polynomials t.s :=
    ⟨ha.2.1,a,ha.1,hI j⟩
  rw [gainAt,RealLocal.G,vol,hw,primitive_direct B.rows B.cell B.meas h ht.2.1,
    fitted_direct ht,hr,mul_comm]

variable (Y : System K e n)
theorem placesGain_eq (hy : RepresentsFamily Y x y T) (ht : Wdata x y T) (p : Nat.Primes) :
    placesGain Y p = sourceGain T p := by
  apply sum_congr rfl
  intro v _
  rw [gainAt_eq (hy p v) (ht.1 p v)]

theorem source_by_prime (hy : RepresentsFamily Y x y T) (ht : Wdata x y T)
    (he : Even n) (p : Nat.Primes) :
    placesPower Y p = Orders.J n * (sourceGain T p - Rsource * heightAt x y p) +
      factor n * Fixed.localContact p + delta p K e/2*squareIntegral n := by
  rw [total_by_prime Y hy he,placesGain_eq Y hy ht]

theorem exact_family (ht : Wdata x y T) (he : Even n) :
    ∃ Y : System K (Module.finrank ℚ K) n, RepresentsFamily Y x y T ∧
      placesGain Y = sourceGain T ∧
      ∀ p, placesPower Y p = Orders.J n * (sourceGain T p - Rsource * heightAt x y p) +
        factor n * Fixed.localContact p + delta p K (Module.finrank ℚ K)/2*squareIntegral n := by
  obtain ⟨Z,hZ⟩ := family_exists ht n
  exact ⟨Z,hZ,funext (placesGain_eq Z hZ ht),source_by_prime Z hZ ht he⟩

end
end Global366.GainLink
#check Global366.GainLink.gainAt_eq
#print axioms Global366.GainLink.gainAt_eq
#check Global366.GainLink.placesGain_eq
#print axioms Global366.GainLink.placesGain_eq
#print axioms Global366.GainLink.source_by_prime
#print axioms Global366.GainLink.exact_family
