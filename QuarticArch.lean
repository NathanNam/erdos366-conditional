import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- The archimedean height of the Laurent quartic family, including the
   rational exponent for uniform rescaling and the finite content. -/
namespace QuarticArch
open Real
noncomputable section
set_option autoImplicit false

def content (a : ℝ) := (1-a)*log 3 / 2
def top (M a : ℝ) := log M / 6 + 0.0001 - content a

def Selected (M a : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧
  log M - 3 * log 3 ≤ a*(4*log M - 3*log 3) ∧
  a*(4*log M - 3*log 3) ≤ log M - 3 * log 3 + 0.000001

lemma size {M : ℝ} (big : 2^94 ≤ M) : 64 ≤ log M ∧ log 3 ≤ 2 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^94) big
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact ⟨by linarith [log_two_gt_d9], by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]⟩

theorem choose {M : ℝ} (big : 2^94 ≤ M) : ∃ a : ℚ, Selected M a := by
  obtain ⟨h,k⟩ := size big
  have pos : 0 < 4*log M - 3*log 3 := by linarith
  obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right pos).mpr
    (show log M - 3*log 3 < log M - 3*log 3 + 0.000001 by linarith))
  have lo := (div_lt_iff₀ pos).mp h₁
  have hi := (lt_div_iff₀ pos).mp h₂
  refine ⟨a,?_,?_,lo.le,hi.le⟩
  · exact (div_pos (by linarith) pos).trans h₁
  · exact h₂.trans ((div_lt_one pos).mpr (by linarith))

theorem paid {M a : ℝ} (big : 2^94 ≤ M) (s : Selected M a) :
    9 ≤ top M a ∧ top M a + content a = log M / 6 + 0.0001 := by
  obtain ⟨h,k⟩ := size big
  have prod := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr s.2.1.le)
  unfold top content
  constructor
  · linarith only [h,prod,s.1]
  · ring

private lemma correction {R : ℝ} (pos : 0 < R) (h : R ≤ (1/200:ℝ)^3) :
    log (1+R^((2:ℝ)/3)) ≤ 0.000025 := by
  have top := Real.rpow_le_rpow pos.le h (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/200),
      show ((3:ℕ):ℝ)*(2/3) = 2 by norm_num,Real.rpow_two] at top
  have lo := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+R^((2:ℝ)/3))
  linarith

private lemma large {M R : ℝ} (big : 2^94 ≤ M) (hr : 1 ≤ R)
    (e : |M*R^3 - R^4| ≤ 8*R^3 + 18*R^2 + 27) :
    R⁻¹ ≤ (1/200:ℝ)^3 ∧ log R ≤ log M + 0.000001 := by
  have pr : 0 < R := by linarith
  have pm : 0 < M := by linarith
  have b : 8*R^3 + 18*R^2 + 27 ≤ 53*R^3 := by
    have x := pow_le_pow_right₀ hr (show 2 ≤ (3:ℕ) by decide)
    have y := one_le_pow₀ hr (n:=3)
    linarith only [x,y]
  have k := abs_le.mp (e.trans b)
  have x : M-53 ≤ R := by
    apply (mul_le_mul_iff_left₀ (pow_pos pr 3)).mp
    linarith only [k.2]
  have y : R ≤ M+53 := by
    apply (mul_le_mul_iff_left₀ (pow_pos pr 3)).mp
    linarith only [k.1]
  constructor
  · rw [← one_div,div_le_iff₀ pr]
    linarith only [big,x]
  · have l := log_le_sub_one_of_pos (div_pos pr pm)
    rw [log_div pr.ne' pm.ne'] at l
    have t : R/M ≤ 1.000001 := (div_le_iff₀ pm).mpr (by linarith)
    linarith

private lemma small {M R : ℝ} (big : 2^94 ≤ M) (pos : 0 < R) (hr : R ≤ 1)
    (e : |M*R^3 - 27| ≤ R^4 + 8*R^3 + 18*R^2) :
    R ≤ (1/200:ℝ)^3 ∧ -log R ≤ (log M - 3*log 3)/3 + 0.000001 := by
  have pm : 0 < M := by linarith
  have k := abs_le.mp e
  have p2 : R^2 ≤ 1 := pow_le_one₀ pos.le hr
  have p3 : R^3 ≤ 1 := pow_le_one₀ pos.le hr
  have p4 : R^4 ≤ 1 := pow_le_one₀ pos.le hr
  have lo : R ≤ (1/200:ℝ)^3 := by
    by_contra! bad
    have x := pow_lt_pow_left₀ bad (by norm_num) (by decide : (3:ℕ) ≠ 0)
    have m := mul_le_mul_of_nonneg_left x.le pm.le
    linarith only [big,m,k.2,p2,p3,p4]
  have shift (n : ℕ) (hn : n ≠ 0) : R^n ≤ (1/200:ℝ)^3 :=
    (pow_le_of_le_one pos.le hr hn).trans lo
  have b : 26.99999 ≤ M*R^3 := by
    linarith only [k.1,shift 2 (by decide),shift 3 (by decide),shift 4 (by decide)]
  have p : 0 < M*R^3 := by positivity
  have q : (3:ℝ)^3/(M*R^3) ≤ 1.000001 := (div_le_iff₀ p).mpr (by linarith)
  have v := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 3^3) p)
  rw [log_div (by norm_num) p.ne',log_mul pm.ne' (by positivity),log_pow,log_pow] at v
  norm_num only [Nat.cast_ofNat] at v
  exact ⟨lo,by linarith only [q,v]⟩

private lemma ranges {w z : ℂ} (root : w^4 + 8*(1-2*z)*w^3 + 18*w^2 - 27 = 0) :
    |16*‖z‖*‖w‖^3 - ‖w‖^4| ≤ 8*‖w‖^3 + 18*‖w‖^2 + 27 ∧
    |16*‖z‖*‖w‖^3 - 27| ≤ ‖w‖^4 + 8*‖w‖^3 + 18*‖w‖^2 := by
  constructor
  · have h := abs_norm_sub_norm_le (16*z*w^3) (w^4)
    have e : 16*z*w^3-w^4 = 8*w^3+18*w^2-27 := by linear_combination -root
    rw [e] at h
    have v := h.trans ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) (le_refl _)))
    simpa only [norm_mul,norm_pow,Complex.norm_ofNat] using v
  · have h := abs_norm_sub_norm_le (- (16*z*w^3)) 27
    have e : -(16*z*w^3)-27 = -(w^4+8*w^3+18*w^2) := by linear_combination root
    rw [e] at h
    have v := h.trans ((norm_neg _).le.trans ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) (le_refl _))))
    simpa only [norm_mul,norm_pow,Complex.norm_ofNat,norm_neg] using v

theorem arch {w z : ℂ} (root : w^4 + 8*(1-2*z)*w^3 + 18*w^2 - 27 = 0)
    (big : 2^94 ≤ 16*‖z‖) {a : ℝ} (s : Selected (16*‖z‖) a) :
    log (‖w‖^(a*(2/3)) + ‖w‖^((a-1)*(2/3))) ≤ top (16*‖z‖) a := by
  have nz : w ≠ 0 := by intro h; rw [h] at root; norm_num at root
  have hp := norm_pos_iff.mpr nz
  obtain ⟨ha,hb,lo,hi⟩ := s
  rcases le_total 1 ‖w‖ with h|h
  · obtain ⟨t,k⟩ := large big h (ranges root).1
    have smallTerm := correction (inv_pos.mpr hp) t
    have id : ‖w‖^((a-1)*(2/3)) = ‖w‖^(a*(2/3)) * (‖w‖⁻¹)^((2:ℝ)/3) := by
      rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← Real.rpow_add hp]
      congr 1
      ring
    rw [id,← mul_one_add,log_mul (by positivity) (by positivity),log_rpow hp]
    unfold top content
    linarith only [mul_le_mul_of_nonneg_left k ha.le,hi,hb,smallTerm]
  · obtain ⟨t,k⟩ := small big hp h (ranges root).2
    have smallTerm := correction hp t
    have id : ‖w‖^(a*(2/3)) = ‖w‖^((a-1)*(2/3)) * ‖w‖^((2:ℝ)/3) := by
      rw [← Real.rpow_add hp]
      congr 1
      ring
    rw [id,add_comm,← mul_one_add,log_mul (by positivity) (by positivity),log_rpow hp]
    unfold top content
    linarith only [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hb.le),lo,ha,smallTerm]

end
end QuarticArch
#print axioms QuarticArch.choose
#print axioms QuarticArch.paid
#print axioms QuarticArch.arch
