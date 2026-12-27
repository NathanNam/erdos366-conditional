import Fibres
import MarkProfile

/-! Enumerate the complex marks with multiplicity. The same index set
    works for a pair of signed quartics and for four sextic fibres. -/
namespace Read366
open Polynomial Profile366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Idx := Bool × Fin 4 × Fin 3

private theorem enumMultiset {α : Type*} (s : Multiset α) {n : ℕ} (hn : s.card=n) :
    ∃ z : Fin n → α, s = ↑(List.ofFn z) := by
  have h : s.toList.length=n := by simpa
  rw [← h]
  exact ⟨s.toList.get, by rw [List.ofFn_get,Multiset.coe_toList]⟩

theorem complexFamily (a b : ℕ) (A : ℤ) (hA : Profile366.signed a b = 64*(A:ℂ)) (ζ : ℂ)
    (hn : ∀ z ∈ (Profile366.quartic a b).roots, ∀ U ∈ Profile366.sixth z,
      Profile366.notReal ζ U) :
    ∃ R : Idx → ℂ, (∀ z, FullPoly (A:ℂ) z = ∏ i, (z-R i)) ∧
      (∀ i, Profile366.notReal ζ (R i)) ∧
      (∑ i, Real.log (Profile366.archSq ζ (R i)))/24 = Profile366.markHeight a b ζ := by
  classical
  obtain ⟨Z,hZ⟩ := enumMultiset (quartic a b).roots
    ((IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (degree_four a b))
  choose U hU using fun i => enumMultiset (sixth (Z i)) (six (Z i))
  let e : Idx ≃ Fin 4 × Fin 6 := Fintype.equivOfCardEq (by norm_num [Idx])
  let R : Fin 4 × Fin 6 → ℂ := fun i => U i.1 i.2
  refine ⟨R ∘ e, ?_, ?_, ?_⟩
  · intro z
    have h6 (i : Fin 4) : z^6-Z i=∏ k, (z-U i k) := by
      have eq := (IsAlgClosed.splits (X^6-C (Z i))).eval_eq_prod_roots_of_monic
        (monic_X_pow_sub_C _ (by decide : 6 ≠ 0)) z
      have hi := hU i
      unfold sixth at hi
      rw [hi,
        Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn] at eq
      simpa using eq
    have h4 := (IsAlgClosed.splits (quartic a b)).eval_eq_prod_roots_of_monic
      (Profile366.monic a b) (z^6)
    rw [hZ,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn] at h4
    have ev : FullPoly (A:ℂ) z = eval (z^6) (quartic a b) := by
      simp [FullPoly,quartic,hA,← pow_mul]
    rw [ev,h4,show (∏ i, (z-(R ∘ e) i)) = ∏ j, (z-R j) from
      e.prod_comp (fun j => z-R j), Fintype.prod_prod_type]
    simp only [Function.comp_apply,R,h6]
  · intro i
    apply hn (Z (e i).1)
    · rw [hZ,Multiset.mem_coe,List.mem_ofFn]
      exact ⟨(e i).1,rfl⟩
    · rw [hU,Multiset.mem_coe,List.mem_ofFn]
      exact ⟨(e i).2,rfl⟩
  · have hs (i : Fin 4) : markSum ζ (Z i) = ∑ j, Real.log (archSq ζ (U i j)) := by
      rw [markSum,hU,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
      rfl
    rw [show (∑ i, Real.log (archSq ζ ((R ∘ e) i))) =
      ∑ j, Real.log (archSq ζ (R j)) from e.sum_comp (fun j => Real.log (archSq ζ (R j))),
      Fintype.sum_prod_type,markHeight,hZ,Multiset.map_coe,Multiset.sum_coe,
      List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,R,hs]

end
end Read366
#print axioms Read366.complexFamily
