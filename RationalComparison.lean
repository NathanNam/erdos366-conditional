import FiniteMark
import RationalFamily

/-! A lossless reduction of the fixed one-mark theorem.
Both sides use finite sums for a fixed mark. There is no uniform bound
here on field degrees, relevant primes, or weight denominators. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {z : E} {S : Finset Nat.Primes} {T : Family E}

def RationalTests (z : E) (S : Finset Nat.Primes) (T : Family E) : Prop :=
  ∀ p ∈ S, ∀ v, Fits (T p v) (atPlace p v 1) (atPlace p v z) ∧
    permitted (T p v) ∧ (T p v).middle = false ∧ ∃ q : ℚ, (T p v).w = (q:ℝ)

/-- The remaining finite-sum estimate for a fixed normalized mark. -/
def RationalComparison : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (z : E),
    Nonrational 1 z → z^2 ≠ -1 →
    ∀ S : Finset Nat.Primes, Support z S → ∀ T : Family E,
    RationalTests z S T → Interior S T →
    gain S T ≤ mass * height S 1 z + (Asource + Profile366.contact)/2

theorem finite_of_mark (hn : Nonrational 1 z) (hb : markBound 1 z)
    (hs : Support z S) (hr : RationalTests z S T) :
    gain S T ≤ mass * height S 1 z + (Asource + Profile366.contact)/2 := by
  choose t ht using fitted_zero hn
  let U : Family E := fun p => if p ∈ S then T p else t p
  have hu : allowed 1 z U := by
    intro p v
    by_cases hp : p ∈ S
    · rw [show U p = T p by simp [U,hp]]
      exact ⟨(hr p hp v).1,(hr p hp v).2.1⟩
    · rw [show U p = t p by simp [U,hp]]
      exact ⟨(ht p v).1,Or.inl (ht p v).2⟩
  have he : gain S U = gain S T := by
    apply sum_congr rfl
    intro p hp
    simp only [U,ite_eq_left hp]
  rw [← he,← finite_estimate hn hs hu]
  exact (mark_iff hn).mp hb U (allowed_data hs.1 hu)

/-- A strict violation persists on every valid finite support for the
mark, with rational weights, increasing order, and strict slack in
the flag half-mass test. -/
theorem rational_failure [IsGalois ℚ E] (hn : Nonrational 1 z)
    (hf : ¬markBound 1 z) (hs : Support z S) :
    ∃ U : Family E, RationalTests z S U ∧ Interior S U ∧ Stable 1 z U ∧
      mass * height S 1 z + (Asource + Profile366.contact)/2 < gain S U := by
  obtain ⟨T,hT⟩ := maximizing_exists hn
  obtain ⟨U,hu,hr,hfail⟩ := rationalFamily hn hs.1 hT
    (fun he => hf ((maximizing_iff hn hT).mpr he))
  exact ⟨U,fun p _ v => ⟨(hu p v).1,(hu p v).2,hr p v⟩,
    finite_interior hn hs hu hfail,(failure_inside hn hu hfail).1,
    lt_of_not_ge (fun hh => hfail ((finite_estimate hn hs hu).mpr hh))⟩

theorem rational_iff : Wcapped ↔ RationalComparison := by
  rw [comparison_iff]
  constructor
  · intro q E _ _ _ z hn _ S hs T hr _
    exact finite_of_mark hn (q E 1 z hn) hs hr
  · intro q E _ _ _ x y h
    obtain ⟨hn,he⟩ := normalize_mark h
    apply he.mp
    by_cases hz : (y/x)^2 = -1
    · exact gaussianMark hz
    by_contra hf
    obtain ⟨S,hs⟩ := support_exists hn
    obtain ⟨U,hr,hu,-,hb⟩ := rational_failure hn hf hs
    exact (not_lt_of_ge (q E _ hn hz S hs U hr hu)) hb

theorem rational_bridge (q : RationalComparison) : Read366.Absolute :=
  bridge (rational_iff.mpr q)

theorem rational_capture (q : RationalComparison) {a b : ℕ}
    (h : Weighted93.Neighbours a b) :
    a ≤ 2^60 ∨ Weighted93.weight a < 2^186 :=
  bounded (rational_iff.mpr q) h

theorem rational_erdos (q : RationalComparison) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  erdos366_of_Wcapped (rational_iff.mpr q) scan

end
end Global366
#print Global366.RationalComparison
#check Global366.rational_failure
#check Global366.rational_erdos
#print axioms Global366.finite_of_mark
#print axioms Global366.rational_failure
#print axioms Global366.rational_iff
#print axioms Global366.rational_bridge
#print axioms Global366.rational_capture
#print axioms Global366.rational_erdos
