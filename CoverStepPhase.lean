import CoverStepFibres

/-! Given the image of a primitive cubic root of unity, two
automorphisms that agree on one lift of each sixth-power value
agree on every root. Three lifts suffice because the four distinct
sixth-power values, when all are present, have product 3^6. -/
namespace Global366.Cover
open Polynomial Read366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A : ℤ} {E : Type} [Field E] [NumberField E]
variable {σ τ : E ≃ₐ[ℚ] E} {Z : E}

/-- A choice for counting, independent of an automorphism. -/
def lift (x : ↥(fibres A E)) := (mem_image.mp x.prop).choose

omit [NumberField E] in
theorem lift_mem (x : ↥(fibres A E)) : lift x ∈ roots24 A E :=
  (mem_image.mp x.prop).choose_spec.1

omit [NumberField E] in
theorem lift_pow (x : ↥(fibres A E)) : (lift x)^6 = x.val :=
  (mem_image.mp x.prop).choose_spec.2

theorem lift_ne (x : ↥(fibres A E)) : lift x ≠ 0 := by
  have h := (mem24 A E _).mp (lift_mem x)
  intro hz
  rw [hz] at h
  norm_num [FullPoly] at h

theorem lift_same {u v : E} (hz : Z^2+Z+1=0) (he : u^6 = v^6)
    (hZ : σ Z = τ Z) (hv : σ v = τ v) : σ u = τ u := by
  have f (w : E) : (u-w)*(u-Z*w)*(u-Z^2*w) = u^3-w^3 := by
    have h : Z^2 = -Z-1 := by linear_combination hz
    rw [h]
    linear_combination (-u*w^2+w^3)*hz
  have h : ((u-v)*(u-Z*v)*(u-Z^2*v))*((u-(-v))*(u-Z*(-v))*(u-Z^2*(-v))) = 0 := by
    rw [f,f]
    linear_combination he
  simp only [mul_eq_zero,sub_eq_zero] at h
  rcases h with ((h|h)|h)|((h|h)|h) <;> simp [h,hZ,hv]

theorem ext_lifts (hK : InCoverField A E) (hz : Z^2+Z+1=0) (hZ : σ Z = τ Z)
    (h : ∀ x : ↥(fibres A E), σ (lift x) = τ (lift x)) : σ = τ := by
  let _ : IsSplittingField ℚ E (coverQ A) := hK
  have he : σ.toAlgHom = τ.toAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet E (coverQ A))
    intro u hu
    change σ u = τ u
    have hroot := (mem_rootSet.mp hu).2
    simp only [coverQ,map_mul,aeval_map_algebraMap,map_add,map_pow,aeval_X,map_one,mul_eq_zero]
      at hroot
    rcases hroot with hr|hr
    · change Read366.evalInt u (coverPoly A) = 0 at hr
      rw [evalCover] at hr
      let x : ↥(fibres A E) := ⟨u^6,mem_image.mpr ⟨u,(mem24 A E _).mpr hr,rfl⟩⟩
      exact lift_same hz (lift_pow x).symm hZ (h x)
    · have hf : (u-Z)*(u+Z+1)=0 := by linear_combination hr - hz
      rcases mul_eq_zero.mp hf with h₁|h₁
      · rw [sub_eq_zero.mp h₁,hZ]
      · have h₂ : u = -Z-1 := by linear_combination h₁
        simp [h₂,hZ]
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

theorem lift_product (hc : (fibres A E).card = 4) :
    (∏ x : ↥(fibres A E), lift x)^6 = (3:E)^6 := by
  rw [← Finset.prod_pow]
  simp_rw [lift_pow]
  rw [prod_coe_sort (fibres A E) (fun i => i)]
  norm_num [fibres_prod A E hc]

theorem three_lifts (hK : InCoverField A E) (hz : Z^2+Z+1=0) :
    ∃ T : Finset ↥(fibres A E), T.card ≤ 3 ∧ ∀ σ τ : E ≃ₐ[ℚ] E, σ Z = τ Z →
      (∀ x ∈ T, σ (lift x) = τ (lift x)) → σ = τ := by
  by_cases hc : (fibres A E).card ≤ 3
  · exact ⟨univ,by rw [card_univ,Fintype.card_coe]; exact hc,
      fun _ _ hZ h => ext_lifts hK hz hZ (fun x => h x (mem_univ _))⟩
  have h4 : (fibres A E).card = 4 := by have := fibres_card A E; omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fibres A E).card by omega)
  let y : ↥(fibres A E) := ⟨x,hx⟩
  let T := univ.erase y
  refine ⟨T,by rw [show T = univ.erase y from rfl,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_coe,h4],?_⟩
  intro σ τ hZ h
  have hp := lift_same hz (lift_product h4) hZ (by simp [map_ofNat])
  have ht : σ (∏ i ∈ T, lift i) = τ (∏ i ∈ T, lift i) := by
    rw [map_prod,map_prod]
    exact prod_congr rfl h
  have hne : τ (∏ i ∈ T, lift i) ≠ 0 := (_root_.map_ne_zero τ).mpr (prod_ne_zero_iff.mpr fun i _ => lift_ne i)
  rw [← prod_erase_mul _ _ (mem_univ y), map_mul, map_mul, ht] at hp
  apply ext_lifts hK hz hZ
  intro z
  by_cases he : z = y
  · rw [he]
    exact mul_left_cancel₀ hne hp
  · exact h z (mem_erase.mpr ⟨he,mem_univ _⟩)

end
end Global366.Cover
#print axioms Global366.Cover.three_lifts
