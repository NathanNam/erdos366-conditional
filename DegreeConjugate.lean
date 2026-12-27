import DegreeOrbit
import MarkSupport
import Orbit93

/-! For the original orientation the octic is irreducible. Thus a
field automorphism followed by two hexagonal motions suffices to
relate any two marks. The mean archimedean norm and the finite
height at each rational prime are independent of the choice. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Finset Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {Z W u v x y : E} {A : ℤ}

theorem arch_aut (σ : E ≃ₐ[ℚ] E) (x y : E) :
    archMean (σ x) (σ y) = archMean x y := by
  let e : (E →ₐ[ℚ] ℂ) ≃ (E →ₐ[ℚ] ℂ) := AlgEquiv.arrowCongr σ.symm AlgEquiv.refl
  exact congrArg (· / (Module.finrank ℚ E : ℝ)) (e.sum_comp
    (fun τ : E →ₐ[ℚ] ℂ => Real.log (Real.sqrt
      ((‖τ x‖^2+‖τ y‖^2+‖τ x+τ y‖^2)/Real.sqrt 3))))

theorem heightAt_aut (σ : E ≃ₐ[ℚ] E) (x y : E) (p : Nat.Primes) :
    heightAt (σ x) (σ y) p = heightAt x y p := by
  let e : (E →ₐ[ℚ] ℂ_[p]) ≃ (E →ₐ[ℚ] ℂ_[p]) := AlgEquiv.arrowCongr σ.symm AlgEquiv.refl
  let f (a b : E) (τ : E →ₐ[ℚ] ℂ_[p]) := Real.log (max ‖τ a‖ ‖τ b‖)
  have hv (a b : E) :
      (∑ τ : E →ₐ[ℚ] ℂ_[p], f a b τ) / (Fintype.card (E →ₐ[ℚ] ℂ_[p]) : ℝ) =
        heightAt a b p := by
    rw [average_atPlace p (f a b) (fun τ τ' h => by simp only [f,h])]
    simp only [heightAt,logSize,f,norm_atPlace]
  rw [← hv,← hv]
  exact congrArg (· / (Fintype.card (E →ₐ[ℚ] ℂ_[p]) : ℝ)) (e.sum_comp (f x y))

theorem motion_heightAt (hm : MotionPair x y u v) (hn : Nonrational x y)
    (p : Nat.Primes) : heightAt u v p = heightAt x y p := by
  unfold heightAt
  apply sum_congr rfl
  intro q _
  obtain ⟨t,ht,_⟩ := fitted_zero hn p q
  obtain ⟨_,_,_,he⟩ := Motion.test (hm.2.2 p q) ht
  simp only [logSize,← norm_atPlace,he]

private theorem octic_zero (hu : FullPoly (A:E) u = 0) :
    aeval (u^3) ((Orbit93.P (-A-1)).map (Int.castRingHom ℚ)) = 0 := by
  simp [Orbit93.P,map_ofNat]
  unfold FullPoly at hu
  linear_combination hu

variable [IsGalois ℚ E]

theorem cube_conjugate (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0)
    (hv : FullPoly (A:E) v = 0) : ∃ σ : E ≃ₐ[ℚ] E, (σ v)^3=u^3 := by
  have hi := Orbit93.irreducible_Q (-A-1) (by linarith)
  have hm := minpoly.eq_of_irreducible_of_monic hi (octic_zero hu)
    ((Orbit93.monic_P _).map _)
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root
    (IsIntegral.of_finite ℚ (u^3)).isAlgebraic (hm ▸ octic_zero hv)
  exact ⟨σ,by rw [← map_pow,hσ]⟩

theorem conjugate_motion (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0)
    (hv : FullPoly (A:E) v = 0) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0) :
    ∃ σ : E ≃ₐ[ℚ] E,
      MotionPair (1-u) (Z-Z^2*u) (σ (1-v)) (σ (W-W^2*v)) := by
  obtain ⟨σ,hσ⟩ := cube_conjugate hA hu hv
  have hζ : (σ W)^2+σ W+1=0 := by simpa using congrArg σ hw
  refine ⟨σ,?_⟩
  rw [map_sub,map_one,map_sub,map_mul,map_pow]
  exact (rotate_cube hz hσ).trans (reflect_cover hz hζ _)

theorem common_arch (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0)
    (hv : FullPoly (A:E) v = 0) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0) :
    archMean (1-v) (W-W^2*v) = archMean (1-u) (Z-Z^2*u) := by
  obtain ⟨σ,hm⟩ := conjugate_motion hA hu hv hz hw
  exact (arch_aut σ _ _).symm.trans hm.2.1

theorem common_heightAt (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0)
    (hv : FullPoly (A:E) v = 0) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (p : Nat.Primes) :
    heightAt (1-v) (W-W^2*v) p = heightAt (1-u) (Z-Z^2*u) p := by
  obtain ⟨σ,hm⟩ := conjugate_motion hA hu hv hz hw
  exact (heightAt_aut σ _ _ p).symm.trans (motion_heightAt hm hn p)

theorem common_projective (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0)
    (hv : FullPoly (A:E) v = 0) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) :
    projective (1-v) (W-W^2*v) = projective (1-u) (Z-Z^2*u) := by
  rw [projective,projective,common_arch hA hu hv hz hw,
    funext (common_heightAt hA hu hv hz hw hn)]
end
end Global366
#print axioms Global366.cube_conjugate
#print axioms Global366.conjugate_motion
#print axioms Global366.common_arch
#print axioms Global366.common_heightAt
#print axioms Global366.common_projective
