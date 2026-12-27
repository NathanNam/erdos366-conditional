import DegreeNorm

/-! If a chart has a finite loss, the root is a unit at that place.
Then the determinant bound also controls the integral reciprocal.
At every other place the reciprocal is already integral. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E] {A : ℤ} {Z u : E} {a : ℕ}

theorem cover_log_size (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (p : Nat.Primes) (q : PPlace E p.val) :
    log (q.val.abv (3/u^3)) ≤ 2 * logSize p q (1-u) (Z-Z^2*u) := by
  let τ := atPlace p q
  have hn : ‖τ Z‖=1 := by
    have h := Fontaine93.zetaUnit (p:=p)
      (show (τ Z)^2+τ Z+1=0 by simpa using congrArg τ hz)
    simpa only [VExact,neg_zero,rpow_zero] using h
  let M := max (q.val.abv (1-u)) (q.val.abv (Z-Z^2*u))
  change _ ≤ 2*log M
  rcases le_or_gt 1 M with hM|hM
  · exact le_trans (log_nonpos (q.val.abv.nonneg _)
      ((FinPlace.isIntegral_iff _).mp (cover_reciprocal hu) q.val))
      (mul_nonneg (by norm_num) (log_nonneg hM))
  have hub : ‖τ u‖ = 1 := by
    have hb : ‖τ (1-u)‖ < 1 := by
      rw [norm_atPlace]
      exact (le_max_left _ _).trans_lt hM
    have hc : (1:ℝ) ≤ max ‖τ (1-u)‖ ‖τ u‖ := by
      have h := IsUltrametricDist.norm_add_le_max (τ (1-u)) (τ u)
      rwa [← map_add,sub_add_cancel,map_one,norm_one] at h
    refine le_antisymm ?_ ((le_max_iff.mp hc).resolve_left hb.not_ge)
    rw [norm_atPlace]
    exact (FinPlace.isIntegral_iff _).mp (cover_integral hu) q.val
  have hsq : (Z-Z^2)^2 = -3 := by linear_combination (Z^2-3*Z+3)*hz
  have h0 : Z-Z^2 ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  have hb : ‖τ (Z-Z^2)‖ ≤ M := by
    simp only [M,← norm_atPlace]
    rw [show Z-Z^2 = (Z-Z^2*u) - Z^2*(1-u) by ring,map_sub τ (Z-Z^2*u),sub_eq_add_neg]
    apply le_trans (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_neg,map_mul,norm_mul,map_pow,norm_pow,hn,one_pow,one_mul,max_comm]
  have he : q.val.abv (3/u^3) = ‖τ (Z-Z^2)‖^2 := by
    rw [← norm_atPlace,← norm_pow,← map_pow,hsq,map_neg,norm_neg]
    change ‖τ (3/u^3)‖ = ‖τ 3‖
    rw [map_div₀,norm_div,map_pow,norm_pow,hub,one_pow,div_one]
  rw [he,log_pow]
  push_cast
  exact mul_le_mul_of_nonneg_left (log_le_log
    (norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr h0)) hb) (by norm_num)

theorem cover_finite_strong (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u = 0) :
    -(log 3 / 8) ≤ ∑' p, heightAt (1-u) (Z-Z^2*u) p := by
  have H := hasSum_finite_log (3/u^3)
  rw [reciprocal_average hA hu] at H
  by_cases hs : Summable (heightAt (1-u) (Z-Z^2*u))
  swap
  · rw [tsum_eq_zero_of_not_summable hs]
    exact neg_nonpos.mpr (div_nonneg (log_nonneg (by norm_num)) (by norm_num))
  have hb : -(log 3/4) ≤ 2*(∑' p, heightAt (1-u) (Z-Z^2*u) p) := by
    refine hasSum_le ?_ H (hs.hasSum.mul_left 2)
    intro p
    simp only [heightAt,mul_sum]
    apply sum_le_sum
    intro v _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cover_log_size hz hu p v) (Place.weight_pos _).le
  linarith only [hb]

theorem cover_height_strong [IsGalois ℚ E] (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hK : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    log a / 24 + log 2 / 4 + log 3/16 ≤ projective (1-u) (Z-Z^2*u) := by
  rw [projective,exact_cover_arch ha e hK hz hu]
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  linarith only [lower_arch_average ha,cover_finite_strong hA hz hu]

end
end Global366
#print axioms Global366.cover_log_size
#print axioms Global366.cover_finite_strong
#print axioms Global366.cover_height_strong
