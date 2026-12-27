import SpectralW

/-! Bound the projective height of every cover mark from the size of
the signed parameter. All finite contributions are nonpositive. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550
variable {E : Type} [Field E] [NumberField E] {A : ℤ} {Z u : E}

omit [NumberField E] in
theorem cover_integral (hu : FullPoly (A:E) u = 0) : IsIntegral ℤ u := by
  refine ⟨coverPoly A,?_,?_⟩
  · unfold coverPoly
    monicity!
  · exact (evalCover A u).trans hu

theorem cover_finite (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (p : Nat.Primes) : heightAt (1-u) (Z-Z^2*u) p ≤ 0 := by
  have hZ : IsIntegral ℤ Z := by
    refine ⟨Polynomial.X^2 + Polynomial.X + 1,?_,?_⟩
    · monicity!
    · simpa using hz
  have hU := cover_integral hu
  have hX := (FinPlace.isIntegral_iff _).mp ((isIntegral_one : IsIntegral ℤ (1:E)).sub hU)
  have hY := (FinPlace.isIntegral_iff _).mp (hZ.sub ((hZ.pow 2).mul hU))
  apply sum_nonpos
  intro v _
  exact mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
    (Real.log_nonpos (le_max_of_le_left (v.val.abv.nonneg _)) (max_le (hX _) (hY _)))

private theorem cover_radius {x t : ℝ} (h : Weighted93.Radius t x)
    (ht : t ≤ 2^456) : x ≤ (2^78)^6 := by
  by_contra! hx
  obtain ⟨hp,h1,_⟩ := h
  have h18 : 18 ≤ x := (show (18:ℝ) ≤ (2^78)^6 by norm_num).trans hx.le
  have hx1 : x/2 ≤ |x-1| := le_trans (by linarith) (le_abs_self _)
  have hx9 : x/2 ≤ |x-9| := le_trans (by linarith) (le_abs_self _)
  have hl : x^3 * (x/16) ≤ x^3 * (64*t) := calc
    x^3 * (x/16) = (x/2)*(x/2)^3 := by ring
    _ ≤ |x-1| * |x-9|^3 := by gcongr
    _ ≤ 64*t*x^3 := h1
    _ = _ := mul_comm _ _
  linarith only [hx,ht,(mul_le_mul_iff_right₀ (pow_pos hp 3)).mp hl]

theorem cover_norm {w : ℂ} (hu : FullPoly (A:ℂ) w = 0)
    (hA : A.natAbs ≤ 2^456) : ‖w‖ ≤ 2^78 := by
  by_cases hw : w=0
  · rw [hw,norm_zero]; positivity
  have hn : ‖64*(A:ℂ)‖ = 64*(A.natAbs:ℝ) := by
    rw [norm_mul]
    simp
  have hh : (w^6-1)*(w^6-9)^3 = (64*(A:ℂ))*(w^6)^3 := by
    rw [← pow_mul]
    exact sub_eq_zero.mp hu
  have hr := Weighted93.radius_of_root (pow_ne_zero 6 hw) hn hh
  have hb := cover_radius hr (by exact_mod_cast hA)
  rw [norm_pow] at hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 6≠0)).mp hb

theorem cover_arch (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hA : A.natAbs ≤ 2^456) : archMean (1-u) (Z-Z^2*u) ≤ 55 := by
  have one (e : E →ₐ[ℚ] ℂ) :
      Real.log (Real.sqrt ((‖e (1-u)‖^2 + ‖e (Z-Z^2*u)‖^2 +
        ‖e (1-u)+e (Z-Z^2*u)‖^2)/Real.sqrt 3)) ≤ 55 := by
    have he : FullPoly (A:ℂ) (e u) = 0 := by simpa [FullPoly,map_ofNat] using congrArg e hu
    have hw := cover_norm he hA
    have hz' : (e Z)^2+e Z+1=0 := by simpa using congrArg e hz
    simp only [map_sub,map_mul,map_pow,map_one]
    change Real.log (Real.sqrt (archSq (e Z) (e u))) ≤ 55
    rw [sameHex hz' (zeta_eq hexRoot_coords.1 hexRoot_coords.2),
      hex_identity _ _ hexRoot_coords.1 hexRoot_coords.2]
    have hl : Real.sqrt 3 * (1 + ‖e u‖^2) ≤ ((2:ℝ)^79)^2 := calc
      Real.sqrt 3 * (1 + ‖e u‖^2) ≤ (2:ℝ) * (1 + (2^78)^2) := by
        have ht : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        gcongr
      _ ≤ ((2:ℝ)^79)^2 := by norm_num
    have hlog := Real.log_le_log (by positivity) hl
    rw [Real.log_pow,Real.log_pow] at hlog
    rw [Real.log_sqrt (by positivity)]
    push_cast at hlog
    linarith only [hlog,Real.log_two_lt_d9]
  unfold archMean
  rw [div_le_iff₀ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)) :
    (0:ℝ)<Module.finrank ℚ E)]
  have hb := sum_le_sum (s:=univ) (fun e _ => one e)
  rw [sum_const,card_univ,AlgHom.card,nsmul_eq_mul,mul_comm _ (55:ℝ)] at hb
  exact hb

theorem cover_height_sharp (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hA : A.natAbs ≤ 2^456) : projective (1-u) (Z-Z^2*u) ≤ 55 :=
  add_le_of_le_of_nonpos (cover_arch hz hu hA) (tsum_nonpos (cover_finite hz hu))

theorem cover_height (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hA : A.natAbs ≤ 2^456) : projective (1-u) (Z-Z^2*u) ≤ 60 :=
  (cover_height_sharp hz hu hA).trans (by norm_num)

end
end Global366
#print axioms Global366.cover_finite
#print axioms Global366.cover_norm
#print axioms Global366.cover_arch
#print axioms Global366.cover_height_sharp
#print axioms Global366.cover_height
