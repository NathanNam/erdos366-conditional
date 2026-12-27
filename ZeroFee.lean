import ZeroDirect

/-! For the zero root the height of the flag pays for the full
integral as soon as the norm form is sufficiently large. -/
namespace Global366
open Read366 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {g h : ℝ → ℝ} {w f : ℝ}

theorem feeRate (hg : Continuous g) (hh : Continuous h) (hw : 0 ≤ w)
    (c : ℝ) (hgx : ∀ x, 0 ≤ x → g x ≤ c*x)
    (hhx : ∀ x, 0 ≤ x → h x ≤ c*x)
    (hf : c*Real.log 5 ≤ Real.log f/4) : total g h w f ≤ 0 := by
  have bound {u : ℝ → ℝ} (hu : Continuous u) (hx : ∀ x, 0 ≤ x → u x ≤ c*x)
      {a b : ℝ} (ha : 0<a) (hab : a ≤ b) :
      (∫ r in a..b, u (w/r)) ≤ ∫ r in a..b, (c*w)/r := by
    apply integral_mono_on hab (hu.comp_continuousOn
      (continuousRatio w ha (ha.trans_le hab))).intervalIntegrable
      (continuousRatio (c*w) ha (ha.trans_le hab)).intervalIntegrable
    intro r hr
    rw [mul_div_assoc]
    exact hx _ (div_nonneg hw (ha.le.trans hr.1))
  have z := add_le_add (add_le_add
    (bound hg hgx (a:=1/5) (b:=4/15) (by norm_num) (by norm_num))
    (bound hh hhx (a:=4/15) (b:=4/5) (by norm_num) (by norm_num)))
    (bound hg hgx (a:=4/5) (b:=1) (by norm_num) (by norm_num))
  have i {a b : ℝ} (ha : 0<a) (hb : 0<b) :=
    (continuousRatio (c*w) ha hb).intervalIntegrable (μ:=MeasureTheory.volume)
  rw [integral_add_adjacent_intervals (i (by norm_num) (by norm_num))
      (i (by norm_num) (by norm_num)),
    integral_add_adjacent_intervals (i (by norm_num) (by norm_num))
      (i (by norm_num) (by norm_num))] at z
  have hi : (∫ r in (1/5:ℝ)..1, (c*w)/r) = (c*w)*Real.log 5 := by
    simp only [div_eq_mul_inv]
    rw [integral_const_mul,integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [hi] at z
  unfold total
  linarith only [z,mul_le_mul_of_nonneg_left hf hw]

theorem feeGood (hg : Continuous g) (hh : Continuous h) (hw : 0 ≤ w)
    (hgx : ∀ x, 0 ≤ x → g x ≤ x/2) (h₁ : Real.log 5 / 2 ≤ Real.log f / 4)
    (h₂ : (∀ x, 0 ≤ x → h x ≤ 0) ∨
      ((∀ x, 0 ≤ x → h x ≤ x) ∧ Real.log 5 ≤ Real.log f / 4)) :
    total g h w f ≤ 0 := by
  rcases h₂ with he|⟨he,hf⟩
  · exact feeRate hg hh hw (1/2) (fun x hx => by linarith [hgx x hx])
      (fun x hx => by linarith [he x hx]) (by linarith)
  · exact feeRate hg hh hw 1 (fun x hx => by linarith [hgx x hx])
      (fun x hx => by linarith [he x hx]) (by linarith)
end
end Global366
#print axioms Global366.feeGood
