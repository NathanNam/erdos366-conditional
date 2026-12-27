import Transfer
import CommonField
import Absolute

/-! The hexagonal norm is unchanged when the third root of unity is
    replaced by its conjugate. Complete root lists preserve the sum. -/
namespace Global366
open Polynomial Read366 Profile366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def archMean {E : Type} [Field E] [NumberField E] (x y : E) : ℝ :=
  (∑ τ : E →ₐ[ℚ] ℂ, Real.log (Real.sqrt
    ((‖τ x‖^2 + ‖τ y‖^2 + ‖τ x+τ y‖^2)/Real.sqrt 3))) / (Module.finrank ℚ E : ℝ)

theorem zeta_eq {ζ : ℂ} (hr : ζ.re= -1/2) (hi : ζ.im^2=3/4) : ζ^2+ζ+1=0 := by
  apply Complex.ext <;>
    simp [pow_two,Complex.mul_re,Complex.mul_im,hr] <;> nlinarith

theorem sameHex {ζ ξ : ℂ} (hz : ζ^2+ζ+1=0) (hx : ξ^2+ξ+1=0) (u : ℂ) :
    archSq ζ u = archSq ξ u := by
  have h : (ζ-ξ)*(ζ+ξ+1)=0 := by linear_combination hz-hx
  rcases mul_eq_zero.mp h with he|he
  · rw [sub_eq_zero.mp he]
  have h1 : ζ-ζ^2*u = -((1-u)+(ξ-ξ^2*u)) := by
    linear_combination (1+u)*he - u*hz - u*hx
  have h2 : (1-u)+(ζ-ζ^2*u) = -(ξ-ξ^2*u) := by rw [h1]; ring
  unfold archSq
  rw [h2,h1,norm_neg,norm_neg]
  ring

variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]

theorem arch_sum (e : E →ₐ[ℚ] ℂ) (P : ℤ[X]) (U : ι → E)
    (hR : ∀ z : ℂ, Read366.evalInt z P = ∏ i, (z-e (U i)))
    (Z : E) (hz : Z^2+Z+1=0) :
    (∑ i, archMean (1-U i) (Z-Z^2*U i)) =
      (∑ i, Real.log (Profile366.archSq (e Z) (e (U i)))) / 2 := by
  have hZ (τ : E →ₐ[ℚ] ℂ) : (τ Z)^2 + τ Z + 1 = 0 := by
    simpa using congrArg τ hz
  have one (τ : E →ₐ[ℚ] ℂ) :
      (∑ i, Real.log (Real.sqrt (archSq (τ Z) (τ (U i))))) =
      (∑ i, Real.log (archSq (e Z) (e (U i)))) / 2 := by
    obtain ⟨π,hπ⟩ := transfer e τ P U hR (fun i => e (U i)) hR
    have pos (i) : 0 ≤ archSq (τ Z) (τ (U i)) := by unfold archSq; positivity
    simp_rw [fun i => Real.log_sqrt (pos i), sameHex (hZ τ) (hZ e), hπ]
    rw [← Finset.sum_div,Equiv.sum_comp π (fun i => Real.log (archSq (e Z) (e (U i))))]
  unfold archMean
  simp only [map_sub,map_one,map_mul,map_pow]
  rw [← Finset.sum_div,Finset.sum_comm]
  change (∑ τ : E →ₐ[ℚ] ℂ, ∑ i, Real.log (Real.sqrt (archSq (τ Z) (τ (U i))))) /
    (Module.finrank ℚ E : ℝ) = _
  simp_rw [one]
  rw [Finset.sum_const,Finset.card_univ,AlgHom.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne')

end
end Global366
#print axioms Global366.zeta_eq
#print axioms Global366.sameHex
#print axioms Global366.arch_sum
