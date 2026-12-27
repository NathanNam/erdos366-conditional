import ColumnGlobal
import GainSupport
import SmallFlags
import ZeroConstants

/-! Unconditional estimates for a concentrated flag. The constant bound
uses a direct enclosure of the fixed spectral fee, without the paper's
appeal to the stable comparison on a rational auxiliary mark. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {x y : E} {T : Family E}

def estimate (x y : E) (T : Family E) :=
  (∑' p, sourceGain T p) ≤ mass * projective x y + Asource/2 + totalCost T

theorem spectral_iff :
    SpectralW ↔ ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
      (x y : E), Nonrational x y → ∀ T : Family E, Wdata x y T → estimate x y T := by
  constructor
  · intro h E _ _ _ x y hn T ht
    obtain ⟨G,hG,hb⟩ := h E x y hn T ht
    unfold estimate totalCost
    rwa [hG.tsum_eq,← Rsource_eq]
  · intro h E _ _ _ x y hn T ht
    refine ⟨_,(gain_summable hn ht).hasSum,?_⟩
    rw [Rsource_eq]
    exact h E x y hn T ht

theorem B_lower : (2.708:ℝ) ≤ Bsource := by
  rw [Bsource_eq]
  have h := Spectral93.log_1.2
  rw [one_div,Real.log_inv] at h
  linarith

theorem charge_upper : Profile366.contact - Asource ≤ (2.717:ℝ) := by
  rw [Asource_eq, Profile366.contact]
  linarith only [fee_lower,Spectral93.log_three.2,Real.log_two_lt_d9]

theorem short_height (a : Flag) (hs : flagHeight a < Bsource/2) :
    flagHeight a ≤ 1.05 := by
  have h := shortFlag a hs
  have h' : (a.form:ℝ) ≤ 7 := by exact_mod_cast (show a.form ≤ 7 by omega)
  have h₀ : (1:ℝ) ≤ a.form := by exact_mod_cast a.form_pos
  have h₁ : (0:ℝ) < a.form := by linarith
  have hs' : (4/3:ℝ)*(a.form:ℝ)^2 ≤ 66 := by nlinarith
  have hl := Real.log_le_log (by positivity) hs'
  have ht := Spectral93.log_hi (x:=66) 66 4.2 0 (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel)
  rw [flagHeight,a.height]
  norm_num at ht
  linarith

/-- Allows the full cost of the other flags to help pay for this line. -/
def paid (T : Family E) (a : Flag) :=
  Profile366.contact - Asource ≤
    Bsource*excessMass a T + 2*(totalCost T - mass*flagHeight a)

theorem estimate_paid (h : Nonrational x y) (ht : Wdata x y T)
    (a : Flag) (ha : paid T a) : estimate x y T := by
  have hg := column_height a h ht (gain_summable h ht).hasSum
  unfold estimate
  unfold paid at ha
  linarith only [hg,ha]

theorem paid_of_gap (ht : Wdata x y T) (a : Flag)
    (k : ℝ) (hgap : k ≤ excessMass a T)
    (hpay : 2.717 ≤ 2.708*k + 2*(k-mass)*flagHeight a) (hk : 0 ≤ k) :
    paid T a := by
  have h1 := mul_le_mul B_lower hgap hk (by linarith [B_lower])
  have h2 := (mul_le_mul_of_nonneg_right hgap (height_flag_pos a).le).trans (cost_covers a ht)
  unfold paid
  linarith only [charge_upper,hpay,h1,h2]

/-- The half-mass boundary is included. The nonrational mark has
mass 4/3, so a rational line is at or above half the total precisely
when its mass minus all other flag mass is at least 4/3. -/
theorem concentrated (h : Nonrational x y) (ht : Wdata x y T) (a : Flag)
    (heavy : mass ≤ excessMass a T) : estimate x y T :=
  estimate_paid h ht a (paid_of_gap ht a mass heavy
    (by rw [sub_self,mul_zero,zero_mul,add_zero]; norm_num [mass]) (by norm_num [mass]))

theorem short_paid (ht : Wdata x y T) (a : Flag)
    (hs : flagHeight a < Bsource/2) (heavy : 23/20 ≤ excessMass a T) : paid T a := by
  apply paid_of_gap ht a (23/20) heavy _ (by norm_num)
  unfold mass
  linarith only [short_height a hs]

/-- Extends the direct argument strictly inside the stable region. -/
theorem short_concentrated (h : Nonrational x y) (ht : Wdata x y T) (a : Flag)
    (hs : flagHeight a < Bsource/2) (heavy : 23/20 ≤ excessMass a T) : estimate x y T :=
  estimate_paid h ht a (short_paid ht a hs heavy)

end
end Global366
#print axioms Global366.spectral_iff
#print axioms Global366.charge_upper
#print axioms Global366.short_height
#print axioms Global366.estimate_paid
#print axioms Global366.concentrated
#print axioms Global366.short_concentrated
