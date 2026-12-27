import Sparse

/-! Joint estimate for the flags with form 1. The first two logarithmic
lemmas repeat the private argument of HeightMinimum for use before the
nonarchimedean inequality. We keep the exact finite-place losses. -/
namespace Global366.HexContacts
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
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

theorem arch_min {x y : E} (hz : x*y*(x+y) ≠ 0) :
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

def X : Flag := ⟨0,-1,1,0,by decide⟩
def Y : Flag := ⟨1,0,0,1,by decide⟩
def Z : Flag := ⟨1,-1,0,1,by decide⟩
def trio : Finset Flag := {X,Y,Z}

variable {x y : E} {S : Finset Nat.Primes} {T : Family E} {L : Finset Flag}

theorem form_one {f : Flag} (hf : f.form = 1) :
    sameLine X f ∨ sameLine Y f ∨ sameLine Z f := by
  have hs := shortFlag_mem f ((below_cutoff_iff _).mpr (by omega))
  have h : ∀ a ∈ shortLines, lineForm a = 1 → a.1 = 0 ∨ a.2 = 0 ∨ a.1 = -a.2 := by
    decide +kernel
  rcases hs with hs|hs
  · have d := h _ hs hf
    simp [sameLine,X,Y,Z] at *
    omega
  · have d := h _ hs (by simpa [lineForm,Flag.form] using hf)
    simp [sameLine,X,Y,Z] at *
    omega

theorem trio_covers (hc : Covers S T L) (he : ∀ f ∈ L, f.form = 1) :
    Covers S T trio := by
  intro p hp v hv
  obtain ⟨f,hf,h⟩ := hc p hp v hv
  have eq : (T p v).f.form = f.form := by
    rcases same_sign h with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Flag.form,hi,hj]
  rcases form_one (eq.trans (he f hf)) with hx|hy|hz
  · exact ⟨X,by simp [trio],hx⟩
  · exact ⟨Y,by simp [trio],hy⟩
  · exact ⟨Z,by simp [trio],hz⟩

theorem contact_three (hn : Nonrational x y) (S : Finset Nat.Primes) :
    contactSum S X x y + contactSum S Y x y + contactSum S Z x y + 3*(Real.log 3/4) ≤
      3 * projective x y := by
  have hx : x ≠ 0 := by simpa using hn.2 0
  have hxy : x+y ≠ 0 := by
    intro hz
    apply hn.2 (-1)
    simpa using eq_neg_of_add_eq_zero_left hz
  have hz := mul_ne_zero (mul_ne_zero hx hn.1) hxy
  have he (p : Nat.Primes) : detAt X x y p + detAt Y x y p + detAt Z x y p =
      3*heightAt x y p - ∑ v : PPlace E p.val, v.place.weight * Real.log (v.val.abv (x*y*(x+y))) := by
    rw [detAt,detAt,detAt,heightAt,← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    simp only [X,Y,Z,Int.cast_zero,Int.cast_neg,Int.cast_one,zero_mul,one_mul,neg_mul,
      sub_zero,sub_neg_eq_add,zero_add,add_comm y x]
    rw [map_mul,map_mul,Real.log_mul (mul_pos (v.val.abv.pos hx) (v.val.abv.pos hn.1)).ne'
      (v.val.abv.pos hxy).ne',Real.log_mul (v.val.abv.pos hx).ne' (v.val.abv.pos hn.1).ne']
    ring
  have hh := ((summable_heightAt hn).hasSum.mul_left 3).sub (hasSum_finite_log (x*y*(x+y)))
  have hb := hh.summable.sum_le_tsum S (fun p _ => by
      rw [← he p]
      exact add_nonneg (add_nonneg (detAt_nonneg hn X p) (detAt_nonneg hn Y p)) (detAt_nonneg hn Z p))
  rw [hh.tsum_eq] at hb
  simp only [← he,sum_add_distrib] at hb
  unfold contactSum projective
  linarith only [hb,arch_min hz]

theorem trio_rate (hn : Nonrational x y) (S : Finset Nat.Primes) :
    ∑ f ∈ trio, rate f * contactSum S f x y ≤
      0.41021 * (3*projective x y - 3*(Real.log 3/4)) := by
  have hX : X ∉ ({Y,Z} : Finset Flag) := by simp [X,Y,Z]
  have hY : Y ∉ ({Z} : Finset Flag) := by simp [Y,Z]
  rw [trio,sum_insert hX,sum_insert hY,sum_singleton,
    show rate X = 0.41021 by norm_num [rate,X,Flag.form],
    show rate Y = 0.41021 by norm_num [rate,Y,Flag.form],
    show rate Z = 0.41021 by norm_num [rate,Z,Flag.form]]
  linarith only [contact_three hn S]

end
end Global366.HexContacts
#print axioms Global366.HexContacts.contact_three
#print axioms Global366.HexContacts.trio_rate
