import RealAverage
import Cells

/-! Identify each shifted word with a continuous curve on the interior of
its own band. Endpoints are omitted because the adjacent words differ. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes}

def BandEq (F : Fontaine p) (J : F.A → ℝ → Prop) (w : ℝ) (f : ℝ → ℝ)
    (L : List (Fin 8)) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ r ∈ Set.Ioo a b, r ≤ 1 →
    (∀ i, L.count i = levels p (1/r) i) → f (1/r) = curve F J w a b r

end
end Global366.GainLink
