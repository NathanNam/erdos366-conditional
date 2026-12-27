import CoverStepField
import MarkOrbit

/-! Counting the distinct marks and sixth-power values on a signed cover. -/
namespace Global366
open Polynomial Read366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable (A : ℤ) (E : Type) [Field E]

namespace Cover

def fibrePoly : E[X] := (X-1)*(X-9)^3-C (64*(A:E))*X^3
def roots24 := ((coverPoly A).map (algebraMap ℤ E)).roots.toFinset
def roots2 := (X^2+X+1 : E[X]).roots.toFinset
def roots6 := (X^6-1 : E[X]).roots.toFinset
def fibres := (roots24 A E).image (fun u => u^6)

theorem roots24_card : (roots24 A E).card ≤ 24 := by
  refine le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans ?_)
  exact (natDegree_map_le.trans (by unfold coverPoly; compute_degree!))

theorem roots2_card : (roots2 E).card ≤ 2 := by
  refine le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans ?_)
  compute_degree!

theorem roots6_card : (roots6 E).card ≤ 6 := by
  refine le_trans (Multiset.toFinset_card_le _) ((card_roots' _).trans ?_)
  compute_degree!

variable [NumberField E]

theorem mem24 (u : E) : u ∈ roots24 A E ↔ FullPoly (A:E) u = 0 := by
  have he (x : E) : eval x ((coverPoly A).map (algebraMap ℤ E)) = FullPoly (A:E) x := by
    simp [coverPoly,FullPoly,eval_ofNat]
  have hp : (coverPoly A).map (algebraMap ℤ E) ≠ 0 := by
    intro h
    have h0 := he 0
    rw [h] at h0
    norm_num [FullPoly] at h0
  rw [roots24,Multiset.mem_toFinset,mem_roots hp,IsRoot.def,he]

theorem mem2 (z : E) : z ∈ roots2 E ↔ z^2+z+1 = 0 := by
  have hp : (X^2+X+1 : E[X]) ≠ 0 := by
    intro h
    have hh := congrArg (eval (0:E)) h
    norm_num at hh
  simp [roots2,mem_roots hp,IsRoot.def]

theorem mem6 (z : E) : z ∈ roots6 E ↔ z^6 = 1 := by
  have hp : (X^6-1 : E[X]) ≠ 0 := by
    intro h
    have hh := congrArg (eval (0:E)) h
    norm_num at hh
  simp [roots6,mem_roots hp,IsRoot.def,sub_eq_zero]

theorem fibre_monic : (fibrePoly A E).Monic := by
  unfold fibrePoly
  monicity!

theorem fibre_degree : (fibrePoly A E).natDegree = 4 := by
  unfold fibrePoly
  compute_degree!

theorem fibres_subset : fibres A E ⊆ (fibrePoly A E).roots.toFinset := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [Multiset.mem_toFinset,mem_roots (fibre_monic A E).ne_zero,IsRoot.def]
  simpa [fibrePoly,FullPoly,eval_ofNat,← pow_mul] using (mem24 A E u).mp hu

theorem fibres_card : (fibres A E).card ≤ 4 := by
  exact (card_le_card (fibres_subset A E)).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (fibre_degree A E).le))

theorem fibres_prod (hc : (fibres A E).card = 4) : ∏ x ∈ fibres A E, x = (729:E) := by
  have he := fibres_subset A E
  have h := card_le_card he
  have h₁ := (fibrePoly A E).roots.toFinset_card_le
  have h₂ := card_roots' (fibrePoly A E)
  have h₃ := fibre_degree A E
  have hs := splits_iff_card_roots.mpr (show (fibrePoly A E).roots.card =
    (fibrePoly A E).natDegree by omega)
  have hnd := Multiset.toFinset_card_eq_card_iff_nodup.mp (show
    (fibrePoly A E).roots.toFinset.card = (fibrePoly A E).roots.card by omega)
  have hprod := hs.coeff_zero_eq_prod_roots_of_monic (fibre_monic A E)
  rw [h₃,coeff_zero_eq_eval_zero] at hprod
  norm_num [fibrePoly] at hprod
  rw [eq_of_subset_of_card_le he (by omega),Finset.prod_eq_multiset_prod]
  simp only [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnd]
  simpa [fibrePoly] using hprod.symm

end Cover
open Cover

theorem cover_orbit_le {A : ℤ} {E : Type} [Field E] [NumberField E] {Z u : E}
    (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0) :
    (orbitSet (1-u) (Z-Z^2*u)).card ≤ 48 := by
  let rows := roots2 E ×ˢ roots24 A E
  let ratio := fun z : E × E => (1-z.2)/(z.1-z.1^2*z.2)
  have hsub : orbitSet (1-u) (Z-Z^2*u) ⊆ rows.image ratio := by
    intro t ht
    obtain ⟨g,rfl⟩ := orbit_mem_iff.mp ht
    apply mem_image.mpr
    refine ⟨(g Z,g u),mem_product.mpr ⟨(mem2 E _).mpr ?_,(mem24 A E _).mpr ?_⟩,?_⟩
    · simpa using congrArg g hz
    · simpa [FullPoly,map_ofNat] using congrArg g hu
    · simp [ratio]
  apply le_trans ((card_le_card hsub).trans card_image_le)
  unfold rows
  rw [card_product]
  exact Nat.mul_le_mul (roots2_card E) (roots24_card A E)

end
end Global366
#print axioms Global366.Cover.fibres_prod
#print axioms Global366.cover_orbit_le
