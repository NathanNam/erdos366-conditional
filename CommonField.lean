import Absolute
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction

/-! One Galois field containing every marked root and the chosen primitive
    cube root of unity. No separability requirement is imposed on P. -/
namespace Global366
open Polynomial Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι]

theorem mappedPoly_ne (P : ℤ[X]) (R : ι → ℂ)
    (hR : ∀ z, evalInt z P = ∏ i, (z-R i)) :
    P.map (algebraMap ℤ ℚ) ≠ 0 := by
  obtain ⟨z,hz⟩ := (Set.finite_range R).exists_notMem
  have hn : ∏ i, (z-R i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩
  intro h
  have eq := aeval_map_algebraMap ℚ z P
  rw [h,map_zero] at eq
  exact hn ((hR z).symm.trans eq.symm)

theorem commonNumberField (P : ℤ[X]) (R : ι → ℂ)
    (hR : ∀ z, evalInt z P = ∏ i, (z-R i)) (ζ : ℂ) (hζ : ζ^2+ζ+1=0) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (_ : IsGalois ℚ E) (e : E →ₐ[ℚ] ℂ) (Z : E) (U : ι → E),
      e Z = ζ ∧ ∀ i, e (U i) = R i := by
  classical
  let Q : ℚ[X] := P.map (algebraMap ℤ ℚ) * (X^2+X+1)
  have hn : Q ≠ 0 := by
    refine mul_ne_zero (mappedPoly_ne P R hR) ?_
    intro h
    have h0 := congrArg (eval (0:ℚ)) h
    norm_num at h0
  let E := Q.SplittingField
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  let e : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hG : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have lift (x : ℂ) (h : aeval x Q = 0) : ∃ y : E, e y = x := by
    change x ∈ e.range
    rw [← IsSplittingField.adjoin_rootSet_eq_range E Q e]
    exact Algebra.subset_adjoin (mem_rootSet.mpr ⟨hn,h⟩)
  obtain ⟨Z,hZ⟩ := lift ζ (by simp [Q,hζ])
  have isRoot (i : ι) : aeval (R i) Q = 0 := by
    have h : aeval (R i) P = 0 := by
      change evalInt (R i) P = 0
      rw [hR]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [Q,map_mul,aeval_map_algebraMap,h,zero_mul]
  choose U hU using fun i => lift _ (isRoot i)
  exact ⟨E,inferInstance,inferInstance,hG,e,Z,U,hZ,hU⟩

end
end Global366
#print axioms Global366.commonNumberField
