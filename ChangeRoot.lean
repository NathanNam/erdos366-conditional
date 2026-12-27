import ChangeNumber
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Tower

/-! An integral constant from a domain is a root of a single integral
polynomial throughout the coefficient ring. Its derivative stays nonzero
under every homomorphism into a field of characteristic zero. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets NumberField Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem integral_root {A S L : Type*} [CommRing A] [IsDomain A] [CommRing S]
    [Field L] [CharZero L] (a : A) (ha : IsIntegral ℤ a)
    (φ : A →+* S) (τ : A →+* L) :
    ∃ g : ℤ[X], eval₂ (Int.castRingHom S) (φ a) g = 0 ∧
      eval₂ (Int.castRingHom L) (τ a) g.derivative ≠ 0 := by
  refine ⟨minpoly ℤ a,?_,?_⟩
  · exact minpoly.aeval_algHom ℤ φ.toIntAlgHom a
  · have hirr : Irreducible ((minpoly ℤ a).map (algebraMap ℤ ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        (minpoly.monic ha).isPrimitive).mp (minpoly.irreducible ha)
    have he : aeval (τ a) ((minpoly ℤ a).map (algebraMap ℤ ℚ)) = 0 := by
      rw [aeval_map_algebraMap]
      exact minpoly.aeval_algHom ℤ τ.toIntAlgHom a
    have hn := hirr.separable.aeval_derivative_ne_zero he
    rw [derivative_map,aeval_map_algebraMap] at hn
    exact hn

variable {p : Nat.Primes} (F : Fontaine p) (K : Type) [Field K] [NumberField K]
  [IsGalois ℚ K]

theorem number_root (a : 𝓞 K) (σ : Fontaine.Branch p K) :
    ∃ g : ℤ[X], eval₂ (Int.castRingHom (actual F K).R) ((actual F K).of a) g = 0 ∧
      eval₂ (Int.castRingHom ℂ_[p]) (σ a) g.derivative ≠ 0 :=
  integral_root a a.isIntegral (actual F K).of (Fontaine.restriction σ)

end
end Global366.Change
#print axioms Global366.Change.integral_root
#print axioms Global366.Change.number_root

