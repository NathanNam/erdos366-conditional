import DetHeight

/-! A universal lower bound for the hexagonal projective height.
The product formula is applied to the nonzero product x·y·(x+y).
At infinity the estimate is the logarithmic AM–GM inequality for
the three squared norms. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {E : Type} [Field E] [NumberField E]

private theorem radial_min {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (a*b*c) + 3*(Real.log 3/4) ≤
      3 * Real.log (Real.sqrt ((a^2+b^2+c^2)/Real.sqrt 3)) := by
  let m := (a^2+b^2+c^2)/3
  have hm : 0 < m := by unfold m; positivity
  have step (x : ℝ) (hx : 0 < x) : 2*Real.log x - Real.log m ≤ x^2/m - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos hx 2) hm)
    rw [Real.log_div (pow_pos hx 2).ne' hm.ne', Real.log_pow] at h
    exact_mod_cast h
  have total : a^2/m + b^2/m + c^2/m = 3 := by
    rw [← add_div,← add_div,div_eq_iff hm.ne']
    unfold m
    ring
  have logm : Real.log m = Real.log (a^2+b^2+c^2) - Real.log 3 :=
    Real.log_div (by positivity) (by norm_num)
  rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne',
    Real.log_sqrt (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_sqrt (by norm_num)]
  linarith only [logm,total,step a ha,step b hb,step c hc]

private theorem arch_min {x y : E} (hz : x*y*(x+y) ≠ 0) :
    (∑ τ : E →ₐ[ℚ] ℂ, Real.log ‖τ (x*y*(x+y))‖) / (Module.finrank ℚ E : ℝ)
      + 3*(Real.log 3/4) ≤ 3*archMean x y := by
  have h (τ : E →ₐ[ℚ] ℂ) :
      Real.log ‖τ (x*y*(x+y))‖ + 3*(Real.log 3/4) ≤
        3 * Real.log (Real.sqrt ((‖τ x‖^2+‖τ y‖^2+‖τ x+τ y‖^2)/Real.sqrt 3)) := by
    have ht := (map_ne_zero_iff τ τ.injective).mpr hz
    rw [map_mul,map_mul,map_add] at ht ⊢
    rw [norm_mul,norm_mul]
    exact radial_min
      (norm_pos_iff.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul ht)))
      (norm_pos_iff.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul ht)))
      (norm_pos_iff.mpr (right_ne_zero_of_mul ht))
  have hn : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have H := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun τ _ => h τ)) hn.le
  rw [sum_add_distrib,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hn.ne',← mul_sum,mul_div_assoc] at H
  exact H

private theorem finite_min {x y : E} (hz : x*y*(x+y) ≠ 0) (p : Nat.Primes) :
    (∑ v : PPlace E p.val, v.place.weight * Real.log (v.val.abv (x*y*(x+y)))) ≤
      3 * heightAt x y p := by
  rw [heightAt,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm (3:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Place.weight_pos _).le
  let m := max (v.val.abv x) (v.val.abv y)
  have hx : v.val.abv x ≤ m := le_max_left _ _
  have hy : v.val.abv y ≤ m := le_max_right _ _
  have hxy : v.val.abv (x+y) ≤ m := by
    unfold m
    rw [← norm_atPlace,← norm_atPlace,← norm_atPlace,map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hm : 0 ≤ m := (v.val.abv.nonneg x).trans hx
  have hd : v.val.abv (x*y*(x+y)) ≤ m^3 := by
    rw [map_mul,map_mul,pow_succ,sq]
    exact mul_le_mul (mul_le_mul hx hy (v.val.abv.nonneg _) hm) hxy (v.val.abv.nonneg _)
      (mul_nonneg hm hm)
  have he := Real.log_le_log (v.val.abv.pos hz) hd
  rw [Real.log_pow] at he
  push_cast at he
  exact he

theorem height_min {x y : E} (h : Nonrational x y) :
    Real.log 3/4 ≤ projective x y := by
  have hx : x ≠ 0 := by simpa using h.2 0
  have hxy : x+y ≠ 0 := by
    intro hz
    apply h.2 (-1)
    simpa using eq_neg_of_add_eq_zero_left hz
  have hz := mul_ne_zero (mul_ne_zero hx h.1) hxy
  have H := hasSum_le (finite_min hz) (hasSum_finite_log (x*y*(x+y)))
    ((summable_heightAt h).hasSum.mul_left 3)
  rw [projective]
  linarith only [arch_min hz,H]

end
end Global366
#print axioms Global366.height_min
