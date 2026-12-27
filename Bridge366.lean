import MinimumFormula
import SlotProfile
import PadicLift

/-! # The route-one bridge for Erdős 366

Wcapped is the mathematical input, specialized to one nonrational
mark, the hexagonal metric, orders 1,2,1 in reciprocal frequency,
integral charts and the two reading orders needed by this application.
Every integrated minimum is specified by its defining property.
The general paper and the input inequality are not proved here. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}


def Wcapped : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (x y : E), Nonrational x y → ∀ T : Family E, Wdata x y T →
    ∀ D₀ : Gains E, (∀ p v, LocalMinimum (T p v) (D₀ p v)) →
      ∃ G : ℝ,
        HasSum (fun p : Nat.Primes => ∑ v : PPlace E p.val,
          v.place.weight * (D₀ p v - Cprime p/2)) G ∧
        G ≤ Rsource * projective x y + Asource/2 +
          ∑' p : Nat.Primes, ∑ v : PPlace E p.val, v.place.weight *
            ((T p v).w * Real.log p.val * max (flagHeight (T p v).f) (-Bsource/2))

/-- Neither absence nor nonuniqueness of local minimizing integrals
can make the comparison empty at a fitted family. -/
theorem unique_prices {x y : E} {T : Family E} (h : Wdata x y T) :
    ∃! D₀ : Gains E, ∀ p v, LocalMinimum (T p v) (D₀ p v) := by
  refine ⟨fun p v => D (T p v) * Real.log p.val,fun p v => ?_,?_⟩
  · exact (localMinimum_iff (h.1 p v) _).mpr rfl
  · intro D₀ hm
    exact funext fun p => funext fun v => (localMinimum_iff (h.1 p v) _).mp (hm p v)

theorem Wcapped_iff : Wcapped ↔ SpectralW := by
  constructor
  · intro hw E field nf gal x y hn T hT
    exact hw E x y hn T hT (fun p v => D (T p v) * Real.log p.val)
      (fun p v => (localMinimum_iff (hT.1 p v) _).mpr rfl)
  · intro hw E field nf gal x y hn T hT D₀ hm
    have he : D₀ = fun p v => D (T p v) * Real.log p.val :=
      funext fun p => funext fun v => (localMinimum_iff (hT.1 p v) _).mp (hm p v)
    subst D₀
    exact hw E x y hn T hT

/-- All root families, including repeated roots and arbitrary choices
of the local factorizations. -/
theorem bridge (w : Wcapped) : Read366.Absolute :=
  absolute_of_W (Wcapped_iff.mp w)

/-- This reduction to the previously searched set uses no scan. -/
theorem bounded (w : Wcapped) {a b : ℕ} (h : Weighted93.Neighbours a b) :
    a ≤ 2^60 ∨ Weighted93.weight a < 2^186 :=
  Read366.captured (Read366.specialize (bridge w)) h

theorem classify (w : Wcapped) (scan : Weighted93.Scan)
    {a b : ℕ} (h : Weighted93.Neighbours a b) :
    (a=8 ∧ b=9) ∨ (a=12167 ∧ b=12168) :=
  Read366.both_directions (Read366.specialize (bridge w)) scan h

theorem erdos366_of_Wcapped (w : Wcapped) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  Read366.route_one (bridge w) scan

end
end Global366
#print Global366.Wcapped
#print axioms Global366.unique_prices
#print axioms Global366.Wcapped_iff
#check Global366.bridge
#print axioms Global366.bridge
#check Global366.bounded
#print axioms Global366.bounded
#print axioms Global366.classify
#check Global366.erdos366_of_Wcapped
#print axioms Global366.erdos366_of_Wcapped
