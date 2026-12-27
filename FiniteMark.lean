import StableComparison

/-! Put both sides on a single finite set of rational primes.
The size of this set depends on z. -/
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

def Support (z : E) (S : Finset Nat.Primes) :=
  MarkSupport 1 z S ∧ ∀ p ∉ S, ∀ v : PPlace E p.val, ‖atPlace p v z‖ = 1

theorem support_exists (h : Nonrational 1 z) : ∃ S, Support z S := by
  obtain ⟨S,hm⟩ := markSupport_exists 1 z h
  have hf := Filter.eventually_cofinite.mp (eventually_unit_at h.1)
  refine ⟨S ∪ hf.toFinset,fun p hp => hm p (fun e => hp (mem_union_left _ e)),?_⟩
  intro p hp
  have he : p ∉ hf.toFinset := fun e => hp (mem_union_right _ e)
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at he
  simpa [VExact] using he

theorem finite_metric (hs : Support z S) : projective 1 z = height S 1 z := by
  have hv : ∀ p ∉ S, heightAt 1 z p = 0 := by
    intro p hp
    simp [heightAt,logSize,← norm_atPlace,hs.2 p hp]
  rw [projective,tsum_eq_sum hv]
  rfl

theorem finite_cost (hs : Support z S) (hu : allowed 1 z T) :
    totalCost T = ∑ p ∈ S, sourceCost T p := by
  apply tsum_eq_sum
  intro p hp
  simp [sourceCost,fun v => (outside_zero hs.1 hu p hp v).1]

def shortRepresentative (a : ℤ × ℤ) (ha : a ∈ shortLines) : Flag :=
  (shortLines_realized a ha).choose

/-- The two concentration tests on a finite list of twelve flags. -/
def Interior (S : Finset Nat.Primes) (T : Family E) :=
  ∀ a, ∀ ha : a ∈ shortLines,
    let f := shortRepresentative a ha
    let e := ∑ p ∈ S, excessAt f T p
    e < 23/20 ∧
    Bsource*e + 2*((∑ p ∈ S, sourceCost T p) - mass*flagHeight f) <
      Profile366.contact - Asource

theorem finite_interior [IsGalois ℚ E] (h : Nonrational 1 z) (hs : Support z S)
    (hu : allowed 1 z T) (hf : ¬ estimate 1 z T) : Interior S T := by
  intro a ha
  obtain ⟨he,hp⟩ := (failure_inside h hu hf).2 (shortRepresentative a ha)
  rw [paid,not_le,finite_cost hs hu,excess_eq_sum hs.1 hu] at hp
  rw [excess_eq_sum hs.1 hu] at he
  exact ⟨he,hp⟩

theorem finite_estimate (h : Nonrational 1 z) (hs : Support z S) (hu : allowed 1 z T) :
    estimate 1 z T ↔ gain S T ≤ mass * height S 1 z + (Asource + Profile366.contact)/2 := by
  rw [estimate_score,finite_metric hs,← score_eq_sum h hs.1 hu]
  constructor <;> intro he <;> linarith only [he]

end
end Global366
#print axioms Global366.support_exists
#print axioms Global366.finite_metric
#print axioms Global366.finite_cost
#print axioms Global366.finite_interior
#print axioms Global366.finite_estimate
