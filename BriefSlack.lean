import FinishDirect

/-! A one-sided additive error in the stable comparison is retained
through the grid reduction. A failure above the relaxed target extends
to a stable family with at least as large an excess. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {x y : E} {T : Family E}
variable {S : Finset Nat.Primes} {δ : ℝ}

def StableComparisonSlack (δ : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (x y : E), Nonrational x y → ∀ T : Family E, Wdata x y T → Stable x y T →
    (∑' p, (sourceGain T p - sourceCost T p)) ≤ Rsource * projective x y + Asource/2 + δ

theorem stable_slack_zero : StableComparisonSlack 0 ↔ StableComparison := by
  simp only [StableComparisonSlack,StableComparison,add_zero]

/-- The same extension gives both stability and the quantitative bound.
An extension known only to violate the zero-error estimate would not suffice. -/
theorem stable_extension_excess [IsGalois ℚ E]
    (hn : Nonrational x y) (ho : Off S x y) (ht : BoxFamily S x y T)
    (hf : Target x y S < gain S T) :
    ∃ U : Family E, Wdata x y U ∧ Stable x y U ∧
      gain S T - Target x y S ≤
        (∑' p, (sourceGain U p - sourceCost U p)) - (Rsource * projective x y + Asource/2) := by
  obtain ⟨U,hu,_,h0,hg⟩ := full_extension hn ho ht
  have hw : Wdata x y U := ⟨fun p v => (hu p v).1,S,h0⟩
  have hfail : ¬estimate x y U := by
    rw [estimate_score,not_le,height_eq S ho]
    unfold Target at hf
    linarith only [hf,hg]
  have he : (∑' p, (sourceGain U p - sourceCost U p)) = score U :=
    ((gain_summable hn hw).hasSum.sub (cost_sum hw)).tsum_eq
  refine ⟨U,hw,(failure_inside hn hu hfail).1,?_⟩
  rw [he,Rsource_eq,height_eq S ho,Target]
  linarith only [hg]

theorem box_of_stable_slack (q : StableComparisonSlack δ) (hd : δ ≤ 0.051) :
    Comparison200 := by
  intro a E _ _ _ e u S hi
  dsimp only
  obtain ⟨_,_,_,_,_,_,_,hne,ho⟩ := hi
  have hn := nonrational hne
  obtain ⟨T,ht,he,_⟩ := grid_maximum hn S
  rw [← he,relaxedTarget]
  have h0 : 0 ≤ tail200 a := le_max_left ..
  by_contra! hf
  obtain ⟨U,hw,hs,hg⟩ := stable_extension_excess hn ho ht (by linarith only [hf,h0])
  linarith only [hf,hg,h0,hd,q E _ _ hn U hw hs]

theorem finish_stable_slack (q : StableComparisonSlack δ) (hd : δ ≤ 0.051)
    (scan : Weighted93.Predecessors200) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  finish_direct (box_of_stable_slack q hd) scan

end
end Global366
#print Global366.StableComparisonSlack
#print axioms Global366.stable_slack_zero
#print axioms Global366.stable_extension_excess
#print axioms Global366.box_of_stable_slack
#check Global366.finish_stable_slack
#print axioms Global366.finish_stable_slack
