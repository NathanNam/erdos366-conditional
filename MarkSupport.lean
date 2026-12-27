import ContactSupport
import GainSupport
import DetHeight

/-! A single exceptional set for all fitted flags and weights of a
    nonrational point. At every place one may choose weight zero. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type} [Field E] [NumberField E]

def MarkSupport (x y : E) (S : Finset Nat.Primes) : Prop :=
  ∀ p ∉ S, 5 ≤ p.val ∧ ∀ (v : PPlace E p.val) (t : Test p),
    Fits t (atPlace p v x) (atPlace p v y) →
      VBound p.val ((prism p).D t.s) 0 ∧
      (flagHeight t.f < Bsource/2 → VExact p.val t.s 0)

theorem markSupport_exists (x y : E) (h : Nonrational x y) : ∃ S, MarkSupport x y S := by
  obtain ⟨U,hu⟩ := goodOutside x y h
  obtain ⟨V,hv⟩ := shortOutside x y h
  refine ⟨U ∪ V ∪ (range 5).subtype Nat.Prime,?_⟩
  intro p hp
  have hu' : p ∉ U := fun h => hp (mem_union_left _ (mem_union_left _ h))
  have hv' : p ∉ V := fun h => hp (mem_union_left _ (mem_union_right _ h))
  refine ⟨?_,fun v t ht => ⟨hu p hu' v t ht,hv p hv' v t ht⟩⟩
  by_contra! hl
  exact hp (mem_union_right _ (mem_subtype.mpr (mem_range.mpr hl)))

private theorem zero_chart {p : Nat.Primes} {x y : ℂ_[p]} (hy : y ≠ 0) :
    ∃ t : Test p, Fits t x y ∧ t.w = 0 := by
  rcases le_total ‖y‖ ‖x‖ with h|h
  · have hx := norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr hy) h)
    let f : Flag := ⟨1,0,0,1,by decide⟩
    have hs : VBound p.val (y/x) 0 := by
      rw [VBound,norm_div,neg_zero,Real.rpow_zero]
      exact (div_le_one (norm_pos_iff.mpr hx)).mpr h
    refine ⟨⟨f,y/x,0,false⟩,⟨⟨x,hx,hs,?_,?_⟩,le_rfl,by simp⟩,rfl⟩
    · simp [f]
    · simp [f,mul_div_cancel₀ _ hx]
  · let f : Flag := ⟨0,1,-1,0,by decide⟩
    have hs : VBound p.val (-x/y) 0 := by
      rw [VBound,norm_div,norm_neg,neg_zero,Real.rpow_zero]
      exact (div_le_one (norm_pos_iff.mpr hy)).mpr h
    refine ⟨⟨f,-x/y,0,false⟩,⟨⟨y,hy,hs,?_,?_⟩,le_rfl,by simp⟩,rfl⟩
    · simp [f,neg_div,mul_div_cancel₀ _ hy]
    · simp [f]

theorem fitted_zero {x y : E} (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val) :
    ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧ t.w=0 :=
  zero_chart ((map_ne_zero_iff (atPlace p v) (atPlace p v).injective).mpr h.1)

end
end Global366
#print axioms Global366.markSupport_exists
#print axioms Global366.fitted_zero
