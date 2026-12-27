import BestMark

/-! Rescaling a nonrational mark leaves every fitted local test unchanged.
    In the height, scaling the hexagonal norm cancels exactly with the
    change in the nonarchimedean norms by the product formula. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {x y r : E}

omit [NumberField E] in
theorem nonrational_scale (h : Nonrational x y) (hr : r ≠ 0) :
    Nonrational (r*x) (r*y) := by
  refine ⟨mul_ne_zero hr h.1,fun q eq => h.2 q (mul_left_cancel₀ hr ?_)⟩
  rw [eq,mul_left_comm]

private theorem fits_mul {p : Nat.Primes} {a b z : ℂ_[p]} {t : Test p}
    (hz : z ≠ 0) (ht : Fits t a b) : Fits t (z*a) (z*b) := by
  obtain ⟨⟨A,hA,hs,hx,hy⟩,h⟩ := ht
  exact ⟨⟨z*A,mul_ne_zero hz hA,hs,by rw [mul_assoc,hx],by rw [mul_assoc,hy]⟩,h⟩

theorem fits_scale {p : Nat.Primes} {a b z : ℂ_[p]} {t : Test p}
    (hz : z ≠ 0) : Fits t (z*a) (z*b) ↔ Fits t a b := by
  refine ⟨fun h => ?_,fits_mul hz⟩
  simpa only [inv_mul_cancel_left₀ hz] using fits_mul (inv_ne_zero hz) h

theorem localTop_scale (x y : E) (hr : r ≠ 0) (p : Nat.Primes) (v : PPlace E p.val) :
    localTop (r*x) (r*y) p v = localTop x y p v := by
  have hz := (map_ne_zero_iff (atPlace p v) (atPlace p v).injective).mpr hr
  simp only [localTop,map_mul,fits_scale hz]

theorem peak_scale (x y : E) (hr : r ≠ 0) : peak (r*x) (r*y) = peak x y := by
  simp only [peak,peakAt,localTop_scale x y hr]

theorem archMean_scale (h : Nonrational x y) (hr : r ≠ 0) :
    archMean (r*x) (r*y) = archMean x y +
      (∑ τ : E →ₐ[ℚ] ℂ, Real.log ‖τ r‖) / (Module.finrank ℚ E : ℝ) := by
  rw [archMean,archMean,← add_div,← sum_add_distrib]
  apply congrArg (· / (Module.finrank ℚ E : ℝ))
  apply sum_congr rfl
  intro τ _
  have hv := norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr h.1)
  have hu := norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hr)
  have hp : 0 < (‖τ x‖^2+‖τ y‖^2+‖τ x+τ y‖^2)/Real.sqrt 3 := by positivity
  rw [map_mul,map_mul,← mul_add,norm_mul,norm_mul,norm_mul,
    show ((‖τ r‖*‖τ x‖)^2+(‖τ r‖*‖τ y‖)^2+(‖τ r‖*‖τ x+τ y‖)^2)/Real.sqrt 3 =
      ‖τ r‖^2*((‖τ x‖^2+‖τ y‖^2+‖τ x+τ y‖^2)/Real.sqrt 3) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hu.le,
    Real.log_mul hu.ne' (Real.sqrt_pos.mpr hp).ne',add_comm]

theorem heightAt_scale (h : Nonrational x y) (hr : r ≠ 0) (p : Nat.Primes) :
    heightAt (r*x) (r*y) p = heightAt x y p +
      ∑ v : PPlace E p.val, v.place.weight * Real.log (v.val.abv r) := by
  rw [heightAt,heightAt,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have hy := norm_pos_iff.mpr ((map_ne_zero_iff (atPlace p v) (atPlace p v).injective).mpr h.1)
  have hu := norm_pos_iff.mpr ((map_ne_zero_iff (atPlace p v) (atPlace p v).injective).mpr hr)
  have hp : 0 < max ‖atPlace p v x‖ ‖atPlace p v y‖ := hy.trans_le (le_max_right ..)
  simp only [logSize,← norm_atPlace,map_mul,← mul_max_of_nonneg _ _ hu.le]
  rw [Real.log_mul hu.ne' hp.ne',mul_add,add_comm]

theorem projective_scale (h : Nonrational x y) (hr : r ≠ 0) :
    projective (r*x) (r*y) = projective x y := by
  have hsum := ((summable_heightAt h).hasSum.add (hasSum_finite_log r)).tsum_eq
  unfold projective
  simp_rw [heightAt_scale h hr]
  rw [archMean_scale h hr,hsum]
  ring

theorem markBound_scale (h : Nonrational x y) (hr : r ≠ 0) :
    markBound (r*x) (r*y) ↔ markBound x y := by
  rw [markBound,peak_scale x y hr,projective_scale h hr,markBound]

theorem normalize_mark (h : Nonrational x y) :
    Nonrational 1 (y/x) ∧ (markBound 1 (y/x) ↔ markBound x y) := by
  have hx : x ≠ 0 := by simpa using h.2 0
  have hr := inv_ne_zero hx
  simpa only [inv_mul_cancel₀ hx,inv_mul_eq_div] using
    And.intro (nonrational_scale h hr) (markBound_scale h hr)

end
end Global366
#print axioms Global366.nonrational_scale
#print axioms Global366.fits_scale
#print axioms Global366.localTop_scale
#print axioms Global366.peak_scale
#print axioms Global366.archMean_scale
#print axioms Global366.heightAt_scale
#print axioms Global366.projective_scale
#print axioms Global366.markBound_scale
#print axioms Global366.normalize_mark
