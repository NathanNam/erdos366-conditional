import DegreeCover

/-! Pick one cube root over each rational octic fibre and one nontrivial
cube root of unity. The ambient field need not be algebraically closed. -/
namespace Global366
open Polynomial Read366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

def fixedZ (E : Type) [Field E] : E :=
  if h : ∃ z : E, z^2+z+1=0 then h.choose else 0

def selectedCube {E : Type} [Field E] (t : E) : E :=
  if h : ∃ z : E, z^3=t then h.choose else 0

def octicForm (E : Type) [Field E] (A : ℤ) : E[X] :=
  (X^2-C 1)*(X^2-C 9)^3-C (64*(A:E))*X^6

def octet (E : Type) [Field E] (A : ℤ) : Finset E :=
  ((octicForm E A).roots.toFinset.filter (fun t => ∃ u : E, u^3=t)).image selectedCube

theorem octet_card (E : Type) [Field E] (A : ℤ) : (octet E A).card ≤ 8 := by
  refine card_image_le.trans ((card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)))
  unfold octicForm
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_mul_le ?_
    rw [natDegree_X_pow_sub_C,natDegree_pow,natDegree_X_pow_sub_C]
  · exact (natDegree_C_mul_le _ _).trans (by simp)

variable {E : Type} [Field E] {A : ℤ} {Z u : E}

theorem fixedZ_spec (hz : Z^2+Z+1=0) : (fixedZ E)^2+fixedZ E+1=0 := by
  have h : ∃ z : E, z^2+z+1=0 := ⟨Z,hz⟩
  rw [fixedZ,dite_eq_left h]
  exact h.choose_spec

theorem octet_spec [CharZero E] (hu : FullPoly (A:E) u = 0) :
    ∃ v ∈ octet E A, FullPoly (A:E) v = 0 ∧ v^3 = u^3 := by
  have hn : octicForm E A ≠ 0 := by
    intro h
    have hh := congrArg (eval (0:E)) h
    norm_num [octicForm] at hh
  have hcu : ∃ v : E, v^3=u^3 := ⟨u,rfl⟩
  have cube : (selectedCube (u^3))^3=u^3 := by
    rw [selectedCube,dite_eq_left hcu]
    exact hcu.choose_spec
  have eval' (x : E) : eval (x^3) (octicForm E A) = FullPoly (A:E) x := by
    simp [octicForm,FullPoly,← pow_mul]
  refine ⟨_,mem_image.mpr ⟨u^3,mem_filter.mpr ⟨?_,hcu⟩,rfl⟩,?_,cube⟩
  · rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def,eval',hu]
  · rw [← eval',cube,eval',hu]

end
end Global366
#print axioms Global366.octet_card
#print axioms Global366.octet_spec
#print axioms Global366.fixedZ_spec
