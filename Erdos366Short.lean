import EnergyAllowance
import EnergySimultaneous

/-!
# Erdős Problem 366: an unconditional bound and a formal conditional deduction

Wrapper for the short version of the paper. It states the two theorems of the
introduction in terms of the declarations of the development and adds nothing
to them. Lean 4.34.1 with the pinned Mathlib; it compiles against the project
of 1,674 modules.

What this file does NOT contain: a proof of Hypothesis A (the stable
comparison), a proof of Hypothesis B (the finite search, run outside Lean),
or the specialization of Theorem 2.1 of the OpenAI preprint to Hypothesis A
(Proposition 2.2 of the paper, a comparison of definitions on paper). So
Corollary 2.3 of the paper is not a Lean theorem. Problem 366 remains open.
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace Erdos366Short

/-- Hypothesis A of the paper: the stable comparison with tolerance `δ`. Not proved. -/
abbrev HypothesisA (δ : ℝ) : Prop := Global366.ImaginaryStableSlack δ

/-- Hypothesis B of the paper: the finite search up to weight `2^200`. Not proved in Lean. -/
abbrev HypothesisB : Prop := Weighted93.Predecessors200

/-- No positive powerful `n` has a cube-full successor. -/
abbrev NoSolution : Prop := ¬∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)

/-- Theorem 1.1. Hypothesis A with any tolerance up to `0.0514157`, together
with Hypothesis B, excludes every solution. -/
theorem theorem_1_1 {δ : ℝ} (hA : HypothesisA δ) (hδ : δ ≤ 0.0514157)
    (hB : HypothesisB) : NoSolution :=
  Global366.SlotEnergy.direct_of_le hA hδ hB

/-- Theorem 1.1, the case `δ = 0.051` named in its statement. -/
theorem theorem_1_1_051 (hA : HypothesisA 0.051) (hB : HypothesisB) : NoSolution :=
  theorem_1_1 hA (by norm_num) hB

/-- The form of Theorem 1.1 behind Corollary 2.3: tolerance zero suffices. -/
theorem theorem_1_1_zero (hA : HypothesisA 0) (hB : HypothesisB) : NoSolution :=
  theorem_1_1 hA (by norm_num) hB

/-- Theorem 1.2. Every solution satisfies `n+1 < 2^456`. No hypothesis. -/
theorem theorem_1_2 {n : ℕ} (hn : 0 < n) (h2 : Nat.Full 2 n) (h3 : Nat.Full 3 (n+1)) :
    n+1 < 2^456 :=
  Consecutive366.original_bound hn h2 h3

end Erdos366Short

#print axioms Erdos366Short.theorem_1_1
#print axioms Erdos366Short.theorem_1_1_051
#print axioms Erdos366Short.theorem_1_1_zero
#print axioms Erdos366Short.theorem_1_2
