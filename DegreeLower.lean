import DegreeFourteen

/-! A lower bound that grows with the parameter. The product over
all 24 roots supplies the mean logarithmic norm. The determinant
of the hexagonal change of coordinates controls all finite losses. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ}

private theorem radial_power {r : ℝ} (hr : 0 ≤ r) :
    (r^6+1)*(r^6+9)^3 ≤ 3^6*(1+r^2)^12 := by
  have h : r^6+1 ≤ (1+r^2)^3 := by
    linear_combination 3 * (sq_nonneg (r^2)) + 3 * (sq_nonneg r)
  have h9 : r^6+9 ≤ 9*(1+r^2)^3 := by linarith only [h,pow_nonneg hr 6]
  calc
    _ ≤ (1+r^2)^3*(9*(1+r^2)^3)^3 := by gcongr
    _ = _ := by ring

private theorem lower_one (ha : 0 < a) {w : ℂ}
    (hw : FullPoly ((-(a:ℤ):ℤ):ℂ) w = 0) :
    log a / 24 + log 2 / 4 + 3*log ‖w‖ / 4 ≤ log (archSq hexRoot w) / 2 := by
  have hn : w ≠ 0 := by intro h; norm_num [FullPoly,h] at hw
  have hc : ‖64*((-(a:ℤ):ℤ):ℂ)‖ = 64*(a:ℝ) := by rw [norm_mul]; simp
  have he : (w^6-1)*(w^6-9)^3 = (64*((-(a:ℤ):ℤ):ℂ))*(w^6)^3 := by
    rw [← pow_mul]
    exact sub_eq_zero.mp hw
  have hr := (Weighted93.radius_of_root (pow_ne_zero 6 hn) hc he).2.2
  rw [norm_pow,← pow_mul] at hr
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hn
  have h := log_le_log (by positivity) (hr.trans (radial_power (norm_nonneg _)))
  rw [show (64:ℝ)=2^6 by norm_num,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at h
  rw [hex_identity _ _ hexRoot_coords.1 hexRoot_coords.2,
    log_mul (by positivity) (by positivity),log_sqrt (by norm_num)]
  push_cast at h
  linarith only [h]

theorem lower_arch_average (ha : 2^60 ≤ a) :
    log a / 24 + log 2 / 4 + 3*log 3/16 ≤ arch a 0 / 2 := by
  let A : ℤ := -(a:ℤ)
  have hsg : Profile366.signed a 0 = 64*(A:ℂ) := by simp [Profile366.signed,A]
  have hx := hexRoot_coords
  obtain ⟨R,hR,_,hH⟩ := complexFamily a 0 A hsg hexRoot
    (fun _ h _ hg => all_nonreal (by omega) h hg hx.1 hx.2)
  have hroot (i : Idx) : FullPoly (A:ℂ) (R i) = 0 := by
    rw [hR]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hp : (∏ i, ‖R i‖) = (3:ℝ)^6 := by
    have h := congrArg norm (hR 0)
    rw [norm_prod] at h
    norm_num [FullPoly] at h
    norm_num
    exact h.symm
  have hn (i : Idx) (_ : i ∈ univ) : ‖R i‖ ≠ 0 :=
    (prod_ne_zero_iff.mp (show (∏ i, ‖R i‖) ≠ 0 by rw [hp]; positivity)) i (mem_univ i)
  have hl := congrArg log hp
  rw [log_prod hn,log_pow] at hl
  have h := sum_le_sum (s:=univ) (fun i _ => lower_one (a:=a) (by omega) (hroot i))
  rw [sum_add_distrib,sum_const,card_univ,cardIdx,nsmul_eq_mul,
    ← sum_div,← mul_sum,← sum_div] at h
  rw [mark_height _ _ _ hx.1 hx.2] at hH
  push_cast at h hl
  linarith only [h,hl,hH]

theorem finite_lower (hz : Z^2+Z+1=0) (u : E) :
    -(log 3 / 2) ≤ ∑' p, heightAt (1-u) (Z-Z^2*u) p := by
  have hsq : (Z-Z^2)^2 = -3 := by linear_combination (Z^2-3*Z+3)*hz
  have h0 : Z-Z^2 ≠ 0 := by
    intro h
    rw [h] at hsq
    norm_num at hsq
  have ht (p : Nat.Primes) (q : PPlace E p.val) :
      log (q.val.abv (Z-Z^2)) ≤ logSize p q (1-u) (Z-Z^2*u) := by
    let τ := atPlace p q
    have hn : ‖τ Z‖=1 := by
      have h := Fontaine93.zetaUnit (p:=p)
        (show (τ Z)^2+τ Z+1=0 by simpa using congrArg τ hz)
      simpa only [VExact,neg_zero,rpow_zero] using h
    apply log_le_log (q.val.abv.pos h0)
    simp only [← norm_atPlace]
    rw [show Z-Z^2 = (Z-Z^2*u) - Z^2*(1-u) by ring,map_sub (atPlace p q) (Z-Z^2*u)]
    rw [sub_eq_add_neg]
    apply le_trans (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_neg,map_mul,norm_mul,map_pow,norm_pow,show ‖atPlace p q Z‖ = 1 from hn,one_pow,one_mul,
      max_comm]
  have hav : (∑ τ : E →ₐ[ℚ] ℂ, log ‖τ (Z-Z^2)‖) / (Module.finrank ℚ E : ℝ) = log 3/2 := by
    have he (τ : E →ₐ[ℚ] ℂ) : log ‖τ (Z-Z^2)‖ = log 3/2 := by
      have e : ‖τ (Z-Z^2)‖^2 = 3 := by
        rw [← norm_pow,← map_pow,hsq]; simp [map_ofNat]
      have hl := congrArg log e
      rw [log_pow] at hl
      push_cast at hl
      linarith only [hl]
    simp_rw [he]
    rw [sum_const,card_univ,AlgHom.card,nsmul_eq_mul,mul_div_cancel_left₀ _
      (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne')]
  have H := hasSum_finite_log (Z-Z^2)
  rw [hav] at H
  by_cases hs : Summable (heightAt (1-u) (Z-Z^2*u))
  swap
  · rw [tsum_eq_zero_of_not_summable hs]
    exact neg_nonpos.mpr (div_nonneg (log_nonneg (by norm_num)) (by norm_num))
  exact hasSum_le (fun p => sum_le_sum (fun q _ =>
    mul_le_mul_of_nonneg_left (ht p q) (Place.weight_pos _).le)) H hs.hasSum

theorem cover_height_lower [IsGalois ℚ E] (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hK : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    log a / 24 + log 2 / 4 - 5*log 3/16 ≤ projective (1-u) (Z-Z^2*u) := by
  rw [projective,exact_cover_arch ha e hK hz hu]
  linarith only [lower_arch_average ha,finite_lower hz u]
end
end Global366
#print axioms Global366.lower_arch_average
#print axioms Global366.finite_lower
#print axioms Global366.cover_height_lower
