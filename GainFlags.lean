import GainArch
import GainArchAvg
import ColumnGlobal

/-! The integral first row of a unimodular flag has unit content at
every finite place. Its logarithmic projective height equals its common
archimedean height. Centered flag terms therefore recover the source
cost separately at every prime and after summation. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K]

theorem flag_logSize (f : Flag) (p : Nat.Primes) (v : PPlace K p.val) :
    logSize p v (f.i:K) (f.j:K) = 0 := by
  have h : max ‖(f.i:ℂ_[p])‖ ‖(f.j:ℂ_[p])‖ = 1 := by
    simpa only [zero_mul,add_zero] using
      f.primitive (show VBound p.val (0:ℂ_[p]) 0 by simp [VBound])
  rw [logSize,← norm_atPlace,← norm_atPlace,map_intCast,map_intCast,h,Real.log_one]

theorem flag_archMean (K : Type) [Field K] [NumberField K] (f : Flag) :
    archMean (f.i:K) (f.j:K) = flagHeight f := by
  change (∑ τ : K →ₐ[ℚ] ℂ, archLog (f.i:K) (f.j:K) τ) / (Module.finrank ℚ K : ℝ) = _
  simp only [archLog_flag,sum_const,card_univ,AlgHom.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne')

theorem flag_projective (K : Type) [Field K] [NumberField K] (f : Flag) :
    projective (f.i:K) (f.j:K) = flagHeight f := by
  simp [projective,flag_archMean,heightAt,flag_logSize]

theorem flag_uncapped (f : Flag) :
    max (flagHeight f) (-Bsource/2) = flagHeight f := by
  apply max_eq_left
  rw [Bsource_eq]
  linarith only [height_flag_pos f, Real.log_pos (by norm_num : (1:ℝ) < 15)]

def flags (T : Family K) (n : ℕ) (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight *
    flagSum n ((T p v).w * Real.log p.val) (flagHeight (T p v).f)

theorem flags_arch (T : Family K) (n : ℕ) (p : Nat.Primes) (τ : K →ₐ[ℚ] ℂ) :
    flags T n p = ∑ v : PPlace K p.val, v.place.weight *
      flagSum n ((T p v).w * Real.log p.val)
        (archLog ((T p v).f.i:K) ((T p v).f.j:K) τ) := by
  simp only [flags,archLog_flag]

theorem flags_eq (T : Family K) (n : ℕ) (p : Nat.Primes) :
    flags T n p = Orders.J n * sourceCost T p := by
  simp only [flags,sourceCost,flag_uncapped,flagSum_eq,mul_sum]
  apply sum_congr rfl
  intro v _
  exact mul_left_comm ..

theorem flags_sum {T : Family K} {x y : K} (ht : Wdata x y T) (n : ℕ) :
    HasSum (flags T n) (Orders.J n * totalCost T) := by
  rw [show flags T n = fun p => Orders.J n * sourceCost T p from funext (flags_eq T n)]
  exact (cost_sum ht).mul_left _

end
end Global366.GainLink
#print axioms Global366.GainLink.flag_logSize
#print axioms Global366.GainLink.flag_archMean
#print axioms Global366.GainLink.flag_projective
#print axioms Global366.GainLink.flag_uncapped
#print axioms Global366.GainLink.flags_arch
#print axioms Global366.GainLink.flags_eq
#print axioms Global366.GainLink.flags_sum
