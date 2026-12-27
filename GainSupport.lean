import FiniteJet
import ColumnBound

/-! Outside the finite exceptional sets of the mark and the weights,
    each local summand vanishes individually. This proves convergence
    of the source gain without a spectral height hypothesis. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

theorem gain_place_zero {t : Test p} {x y : ℂ_[p]} (hp : 5 ≤ p.val)
    (ht : Fits t x y) (hw : t.w = 0) (hd : VBound p.val ((prism p).D t.s) 0) :
    D t * Real.log p.val - Cprime p/2 = 0 := by
  have hi := column_log (c:=0) (a:=1) ht (.inl ⟨rfl,rfl⟩)
  simp only [Cprime_tail hp,hw,zero_mul,mul_zero,zero_div,add_zero,sub_zero] at hi ⊢
  refine le_antisymm hi (mul_nonneg ?_ (Real.log_natCast_nonneg _))
  have hm : t.middle ≠ true := by
    intro hm
    have h := (ht.2.2 hm).2
    omega
  obtain ⟨A,ch⟩ := ht.1
  have hs := ch.2.1
  have h := direct_lower (prism p) (cells _ _ hs) le_rfl (usual (prism p) le_rfl hs hd)
    (show Extra (prism p) t.s (G 0) (H 0 0) 0 0 from Or.inl rfl)
  rw [D,ite_eq_right hm,hw]
  simpa [bands,G,H] using h

theorem gain_support {x y : E} {T : Family E} (h : Nonrational x y) (ht : Wdata x y T) :
    ∃ S : Finset Nat.Primes, ∀ p ∉ S, sourceGain T p = 0 := by
  obtain ⟨U,hu⟩ := goodOutside x y h
  obtain ⟨W,hw⟩ := ht.2
  refine ⟨U ∪ W ∪ (range 5).subtype Nat.Prime,?_⟩
  intro p hp
  have hu' : p ∉ U := fun h => hp (mem_union_left _ (mem_union_left _ h))
  have hw' : p ∉ W := fun h => hp (mem_union_left _ (mem_union_right _ h))
  have h5 : 5 ≤ p.val := by
    by_contra! hl
    exact hp (mem_union_right _ (mem_subtype.mpr (mem_range.mpr hl)))
  unfold sourceGain
  refine sum_eq_zero (fun v _ => ?_)
  have hf := ht.1 p v
  rw [gain_place_zero h5 hf (hw p hw' v) (hu p hu' v _ hf),mul_zero]

theorem gain_summable {x y : E} {T : Family E} (h : Nonrational x y) (ht : Wdata x y T) :
    Summable (sourceGain T) := by
  obtain ⟨S,hS⟩ := gain_support h ht
  exact (hasSum_sum_of_ne_finset_zero hS).summable

end
end Global366
#print axioms Global366.gain_place_zero
#print axioms Global366.gain_support
#print axioms Global366.gain_summable
