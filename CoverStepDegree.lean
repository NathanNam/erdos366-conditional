import CoverStepPhase
import Mathlib.Data.Fintype.Perm

/-! A uniform bound on the degree of the field used for each signed
cover. An automorphism is determined by an image of the cube root of
unity, a permutation of at most four fibres, and at most three phases
in the sixth roots of unity. -/
namespace Global366
open Read366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {A : ℤ} {E : Type} [Field E] [NumberField E] {Z : E}

namespace Cover

theorem map_fibre (σ : E ≃ₐ[ℚ] E) (x : ↥(fibres A E)) :
    σ x.val ∈ fibres A E := by
  refine mem_image.mpr ⟨σ (lift x),(mem24 A E _).mpr ?_,by rw [← map_pow,lift_pow]⟩
  simpa [FullPoly,map_ofNat] using congrArg σ ((mem24 A E _).mp (lift_mem x))

def fibrePerm (A : ℤ) (σ : E ≃ₐ[ℚ] E) : Equiv.Perm ↥(fibres A E) where
  toFun x := ⟨σ x.val,map_fibre σ x⟩
  invFun x := ⟨σ.symm x.val,map_fibre σ.symm x⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.val)

def phase (σ : E ≃ₐ[ℚ] E) (x : ↥(fibres A E)) : ↥(roots6 E) :=
  ⟨σ (lift x) / lift (fibrePerm A σ x),by
    rw [mem6,div_pow,← map_pow,lift_pow,lift_pow]
    exact div_self (show σ x.val ≠ 0 by
      rw [← lift_pow x]
      exact (_root_.map_ne_zero σ).mpr (pow_ne_zero _ (lift_ne x)))⟩

def encode (hz : Z^2+Z+1=0) (T : Finset ↥(fibres A E)) (σ : E ≃ₐ[ℚ] E) :
    ↥(roots2 E) × Equiv.Perm ↥(fibres A E) × (↥T → ↥(roots6 E)) :=
  (⟨σ Z,(mem2 E _).mpr (by simpa using congrArg σ hz)⟩,fibrePerm A σ,fun t => phase σ t.val)

theorem card_codes {T : Finset ↥(fibres A E)} (ht : T.card ≤ 3) :
    Nat.card (↥(roots2 E) × Equiv.Perm ↥(fibres A E) × (↥T → ↥(roots6 E))) ≤ 10368 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe]
  exact Nat.mul_le_mul (roots2_card E) (Nat.mul_le_mul
    (Nat.factorial_le (fibres_card A E))
    ((Nat.pow_le_pow_left (roots6_card E) _).trans (Nat.pow_le_pow_right (by decide) ht)))

end Cover
open Cover

theorem cover_degree_le [IsGalois ℚ E] (hK : InCoverField A E) (hz : Z^2+Z+1=0) :
    Module.finrank ℚ E ≤ 10368 := by
  obtain ⟨T,ht,he⟩ := three_lifts hK hz
  have hinj : Function.Injective (encode hz T) := by
    intro σ τ h
    obtain ⟨hZ,hp,hq⟩ := (show σ Z = τ Z ∧ fibrePerm A σ = fibrePerm A τ ∧
        (fun t : ↥T => phase σ t.val) = (fun t : ↥T => phase τ t.val) from
      ⟨congrArg (fun c => c.1.val) h,congrArg (fun c => c.2.1) h,congrArg (fun c => c.2.2) h⟩)
    apply he σ τ hZ
    intro x hx
    have hh := congrArg Subtype.val (congrFun hq ⟨x,hx⟩)
    change σ (lift x) / lift (fibrePerm A σ x) = τ (lift x) / lift (fibrePerm A τ x) at hh
    rw [hp] at hh
    exact (div_left_inj' (lift_ne _)).mp hh
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_le_card_of_injective _ hinj).trans (card_codes ht)

end
end Global366
#check Global366.cover_degree_le
#print axioms Global366.cover_degree_le
