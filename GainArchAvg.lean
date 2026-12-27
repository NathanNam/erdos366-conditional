import RealApplication

/-! A change of algebraic coordinates by an automorphism permutes all
complex embeddings. Averaging an affine height expression therefore
retains its constant term and acts linearly on the hexagonal log height. -/
namespace Global366.GainLink
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

def archLog (x y : K) (τ : K →ₐ[ℚ] ℂ) : ℝ :=
  Real.log (Real.sqrt ((‖τ x‖^2 + ‖τ y‖^2 + ‖τ x + τ y‖^2)/Real.sqrt 3))

def archAvg (x y : K) (g : K ≃ₐ[ℚ] K) (f : ℝ → ℝ) : ℝ :=
  (∑ τ : K →ₐ[ℚ] ℂ, f (archLog (g x) (g y) τ)) / (Module.finrank ℚ K : ℝ)

theorem archAvg_eq (x y : K) (g : K ≃ₐ[ℚ] K) (f : ℝ → ℝ) :
    archAvg x y g f = (∑ τ : K →ₐ[ℚ] ℂ, f (archLog x y τ)) / (Module.finrank ℚ K : ℝ) := by
  let e : (K →ₐ[ℚ] ℂ) ≃ (K →ₐ[ℚ] ℂ) :=
    { toFun := fun τ => τ.comp g.toAlgHom
      invFun := fun τ => τ.comp g.symm.toAlgHom
      left_inv := fun τ => by ext z; simp
      right_inv := fun τ => by ext z; simp }
  exact congrArg (· / (Module.finrank ℚ K : ℝ)) (Equiv.sum_comp e (fun τ => f (archLog x y τ)))

theorem archAvg_affine (x y : K) (g : K ≃ₐ[ℚ] K) (a b : ℝ) :
    archAvg x y g (fun z => a*z+b) = a * archMean x y + b := by
  have he : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  rw [archAvg_eq, sum_add_distrib, ← mul_sum, sum_const, card_univ, AlgHom.card,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ he, mul_div_assoc]
  rfl

theorem archLog_flag (f : Fontaine93.Flag) (τ : K →ₐ[ℚ] ℂ) :
    archLog (f.i:K) (f.j:K) τ = flagHeight f := by
  simp only [archLog, map_intCast, ← Complex.ofReal_intCast, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, flagHeight, Fontaine93.Flag.normSq]

#print axioms archAvg_eq
#print axioms archAvg_affine
#print axioms archLog_flag
end
end Global366.GainLink
