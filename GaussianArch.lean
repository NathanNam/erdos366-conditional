import GaussianDepth
import ZeroConstants

/-! The Gaussian point has unit finite content everywhere and squared
hexagonal norm 4/√3 at every complex embedding. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Profile366 Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type} [Field E] [NumberField E] {i : E}

private theorem gaussianNorm {z : ℂ} (hz : z^2 = -1) :
    Real.log (Real.sqrt ((‖(1:ℂ)‖^2+‖z‖^2+‖1+z‖^2)/Real.sqrt 3)) =
      Real.log 2 - Real.log 3/4 := by
  have h : ‖z‖^2 = 1 := by rw [← norm_pow,hz,norm_neg,norm_one]
  have h1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have h2 : ‖1+z‖^2 = 2 := by
    rw [← norm_pow,show (1+z)^2=2*z by linear_combination hz,norm_mul,h1]
    norm_num
  rw [norm_one,h,h2,show (1:ℝ)^2+1+2=2^2 by norm_num,
    Real.log_sqrt (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_sqrt (by norm_num)]
  push_cast
  ring

theorem gaussianArch (hi : i^2 = -1) :
    projective 1 i = Real.log 2 - Real.log 3/4 := by
  have hs (p : Nat.Primes) (v : PPlace E p.val) : logSize p v 1 i = 0 := by
    have he : (atPlace p v i)^2 = -1 := by simpa using congrArg (atPlace p v) hi
    have h : ‖atPlace p v i‖ = 1 := by
      simpa [OAI.NumberTheory.Beal.VExact] using gaussianUnit he
    rw [logSize,← norm_atPlace,← norm_atPlace,map_one,norm_one,h,max_self,Real.log_one]
  have hf (p : Nat.Primes) : heightAt 1 i p = 0 := by simp [heightAt,hs]
  have he (τ : E →ₐ[ℚ] ℂ) : (τ i)^2 = -1 := by simpa using congrArg τ hi
  have hn : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [projective,show (∑' p, heightAt 1 i p) = 0 by simp [hf],add_zero,archMean]
  simp only [map_one,fun τ => gaussianNorm (he τ),sum_const,card_univ,AlgHom.card,
    nsmul_eq_mul,mul_div_cancel_left₀ _ hn.ne']

theorem gaussianMargin (hi : i^2 = -1) :
    11/60 * Real.log 2 ≤ mass * projective 1 i + (Asource + Profile366.contact)/2 := by
  rw [gaussianArch hi,mass,Asource_eq,Profile366.contact]
  linarith only [fee_lower,Spectral93.log_three.2,Real.log_two_gt_d9]

end
end Global366
#print axioms Global366.gaussianArch
#print axioms Global366.gaussianMargin
