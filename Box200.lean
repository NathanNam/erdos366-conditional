import BoxInterior
import Slack200

/-! The larger external region allows a 0.051 loss even after rounding
the weights. Above 2^100, retain the increasing part of the budget. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

set_option exponentiation.threshold 600
variable {a : ℕ} {u : E} {e : E →ₐ[ℚ] ℂ} {S : Finset Nat.Primes}

def tail200 (a : ℕ) : ℝ := max 0 (0.0102 * (Real.log a - 100*Real.log 2))

def relaxedTarget (a : ℕ) (x y : E) (S : Finset Nat.Primes) :=
  Target x y S + (0.051 + tail200 a)

def Comparison200 : Prop :=
  ∀ (a : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (u : E) (S : Finset Nat.Primes), Instance a E e u S →
    let x := 1-u
    let y := fixedZ E-(fixedZ E)^2*u
    boxSum S x y ≤ relaxedTarget a x y S

def Interior200 : Prop :=
  ∀ (a : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (u : E) (S : Finset Nat.Primes), Instance a E e u S →
    let x := 1-u
    let y := fixedZ E-(fixedZ E)^2*u
    ∀ T : Family E, Core a S x y T → gain S T ≤ relaxedTarget a x y S

theorem target_le_200 [IsGalois ℚ E] (hi : Instance a E e u S) :
    boxTarget S (1-u) (fixedZ E-(fixedZ E)^2*u) ≤
      relaxedTarget a (1-u) (fixedZ E-(fixedZ E)^2*u) S := by
  obtain ⟨ha,_,_,hk,_,hz,hu,_,ho⟩ := hi
  have h := cover_budget ha e hk hz hu ho
  rw [boxTarget,relaxedTarget,add_assoc]
  refine add_le_add le_rfl ((add_le_add h le_rfl).trans ?_)
  unfold budget tail200
  rcases le_total 0 (0.0102 * (Real.log a - 93*Real.log 2)) with h1|h1
  · rw [max_eq_right h1]
    linarith only [Real.log_two_lt_d9,le_max_right (0:ℝ) (0.0102 * (Real.log a - 100*Real.log 2))]
  · rw [max_eq_left h1]
    linarith only [le_max_left (0:ℝ) (0.0102 * (Real.log a - 100*Real.log 2))]

theorem relax_box (q : BoxComparison) : Comparison200 := by
  intro a E _ _ _ e u S hi
  exact (q a E e u S hi).trans (target_le_200 hi)

theorem interior200_iff : Comparison200 ↔ Interior200 := by
  constructor
  · intro q a E _ _ _ e u S hi
    dsimp only
    intro T ht
    rw [ht.2.1]
    exact q a E e u S hi
  · intro q a E _ _ _ e u S hi
    dsimp only
    by_contra! hf
    obtain ⟨T,ht,_⟩ := core_of_failure hi ((target_le_200 hi).trans_lt hf)
    rw [← ht.2.1] at hf
    exact hf.not_ge (q a E e u S hi T ht)

theorem flex200 (q : Comparison200) (ha : 2^60 ≤ a) (hb : a < 2^456)
    (hs : PrimeRange S) :
    FlexPoint (-(a:ℤ)) S (0.0514 + tail200 a - 1/600) := by
  intro E _ _ _ e Z u hk hz hu hn ho T ht
  obtain ⟨v,hv,U,hw,he,hn',ho',ht',hg,hh⟩ := octet_transfer hz hu hn ho ht
  have hb' := q a E e v S ⟨ha,hb,hs,hk,hv,hw,he,hn',ho'⟩
  have h0 : 0 ≤ 0.051 + tail200 a := add_nonneg (by norm_num) (le_max_left ..)
  have h := box_control_delta h0 (nonrational hn') ho' ht' hs.2.2 (cover_degree_le hk hw)
    ((cover_height_fourteen ha hb.le e hk hw he).trans (by norm_num)) hb'
  unfold Target at h
  rw [hg,hh] at h
  linarith only [h]

end
end Global366

#print Global366.Comparison200
#print axioms Global366.relax_box
#print axioms Global366.interior200_iff
#print axioms Global366.flex200
