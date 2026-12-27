import DegreeHeight
import DetHeight

/-! Multiplying the fourth power of the height factor by an integral
reciprocal cancels large roots against small roots in the mean. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Finset Polynomial Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550
variable {E : Type} [Field E] [NumberField E] {A : ℤ} {Z u : E}

omit [NumberField E] in
theorem cover_reciprocal (hu : FullPoly (A:E) u = 0) : IsIntegral ℤ (3/u^3) := by
  by_cases h : u=0
  · rw [h,zero_pow (by decide : 3≠0),div_zero]; exact isIntegral_zero
  refine ⟨(X^2-C 9)*(X^2-1)^3-C (64*A)*X^2,?_,?_⟩
  · monicity!
  · change aeval (3/u^3) ((X^2-C (9:ℤ))*(X^2-1)^3-C (64*A)*X^2) = 0
    simp [map_ofNat]
    unfold FullPoly at hu
    field_simp
    linear_combination 9 * hu

theorem integral_arch_nonneg {t : E} (ht : IsIntegral ℤ t) :
    0 ≤ ∑ τ : E →ₐ[ℚ] ℂ, log ‖τ t‖ := by
  have hh : -( (∑ τ : E →ₐ[ℚ] ℂ, log ‖τ t‖) / (Module.finrank ℚ E : ℝ)) ≤ 0 := by
    rw [← (hasSum_finite_log t).tsum_eq]
    apply tsum_nonpos
    intro p
    apply sum_nonpos
    intro v _
    exact mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
      (log_nonpos (v.val.abv.nonneg _) ((FinPlace.isIntegral_iff _).mp ht v.val))
  have hp : (0:ℝ)<Module.finrank ℚ E := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E))
  simpa using (le_div_iff₀ hp).mp (neg_nonpos.mp hh)

theorem cover_norm_lower {w : ℂ} (hu : FullPoly (A:ℂ) w = 0)
    (hA : A.natAbs ≤ 2^456) : 1/2^26 ≤ ‖w‖ := by
  have hw : w ≠ 0 := by intro h; norm_num [FullPoly,h] at hu
  have hn : ‖64*(A:ℂ)‖ = 64*(A.natAbs:ℝ) := by
    rw [norm_mul]
    simp
  have hh : (w^6-1)*(w^6-9)^3 = (64*(A:ℂ))*(w^6)^3 := by
    rw [← pow_mul]
    exact sub_eq_zero.mp hu
  have hr := (Weighted93.radius_of_root (pow_ne_zero 6 hw) hn hh).2.1
  rw [norm_pow] at hr
  by_contra! h
  have hc := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 6≠0)
  have h1 : 1/2 ≤ |‖w‖^6-1| := le_trans (by linarith) (neg_le_abs _)
  have h9 : 8 ≤ |‖w‖^6-9| := le_trans (by linarith) (neg_le_abs _)
  have H : (1/2:ℝ) * 8^3 ≤ 64*2^456*((1/2^26)^6)^3 := calc
    _ ≤ |‖w‖^6-1| * |‖w‖^6-9|^3 := by gcongr
    _ ≤ _ := hr
    _ ≤ _ := by
      have h' : (A.natAbs:ℝ) ≤ 2^456 := by exact_mod_cast hA
      gcongr
  norm_num at H

private theorem adjusted {r : ℝ} (hl : 1/2^26 ≤ r) (hh : r ≤ 2^78) :
    log (√(√3*(1+r^2))) + log (3/r^3) / 4 ≤ 15 := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hl
  rw [log_sqrt (by positivity),log_mul (by positivity) (by positivity),log_sqrt
    (by norm_num),log_div (by norm_num) (by positivity),log_pow]
  push_cast
  rcases le_total r 1 with h|h
  · have h1 := log_le_log (by positivity) hl
    rw [log_div (by norm_num) (by positivity),log_pow,log_one] at h1
    have h2 : log (1+r^2) ≤ log 2 := log_le_log (by positivity) (by nlinarith)
    push_cast at h1
    linarith only [h1,h2,log_two_lt_d9,Spectral93.log_three.2]
  · have h1 := log_le_log hp hh
    rw [log_pow] at h1
    have h2 : log (1+r^2) ≤ log (2*r^2) := log_le_log (by positivity) (by nlinarith)
    rw [log_mul (by norm_num) (by positivity),log_pow] at h2
    push_cast at h1 h2
    linarith only [h1,h2,log_two_lt_d9,Spectral93.log_three.2]

theorem cover_arch_fifteen (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hA : A.natAbs ≤ 2^456) : archMean (1-u) (Z-Z^2*u) ≤ 15 := by
  have one (e : E →ₐ[ℚ] ℂ) :
      log (√((‖e (1-u)‖^2 + ‖e (Z-Z^2*u)‖^2 +
        ‖e (1-u)+e (Z-Z^2*u)‖^2)/√3)) + log ‖e (3/u^3)‖ / 4 ≤ 15 := by
    have he : FullPoly (A:ℂ) (e u) = 0 := by simpa [FullPoly,map_ofNat] using congrArg e hu
    have hz' : (e Z)^2+e Z+1=0 := by simpa using congrArg e hz
    simp only [map_sub,map_mul,map_pow,map_one,map_div₀,map_ofNat,norm_div,norm_pow]
    change log (√(archSq (e Z) (e u))) + log (‖(3:ℂ)‖ / ‖e u‖^3) / 4 ≤ 15
    rw [sameHex hz' (zeta_eq hexRoot_coords.1 hexRoot_coords.2),
      hex_identity _ _ hexRoot_coords.1 hexRoot_coords.2]
    simpa using adjusted (cover_norm_lower he hA) (cover_norm he hA)
  unfold archMean
  rw [div_le_iff₀ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)) :
    (0:ℝ)<Module.finrank ℚ E)]
  have hb := sum_le_sum (s:=univ) (fun e _ => one e)
  rw [sum_add_distrib,← sum_div,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,
    mul_comm _ (15:ℝ)] at hb
  exact le_trans (le_add_of_nonneg_right (div_nonneg
    (integral_arch_nonneg (cover_reciprocal hu)) (by norm_num))) hb

theorem cover_height_fifteen (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hA : A.natAbs ≤ 2^456) : projective (1-u) (Z-Z^2*u) ≤ 15 :=
  add_le_of_le_of_nonpos (cover_arch_fifteen hz hu hA) (tsum_nonpos (cover_finite hz hu))

end
end Global366
#print axioms Global366.cover_reciprocal
#print axioms Global366.integral_arch_nonneg
#print axioms Global366.cover_norm_lower
#print axioms Global366.cover_arch_fifteen
#print axioms Global366.cover_height_fifteen
