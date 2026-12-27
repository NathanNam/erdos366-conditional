import RealApplication
import FromPoint

/-! Identifying a continuously extended rational-shift cost with the
continuous direct cell. Rational shifts cover a dense set of frequencies
even for irrational positive weight. Zero weight needs only shift zero. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes}

theorem rat_shift_between {a b w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ r ∈ Set.Ioo a b, ∃ q : ℚ, 0 ≤ q ∧ w/r = q := by
  rcases hw.eq_or_lt with e|hw
  · subst w
    exact ⟨(a+b)/2,⟨by linarith,by linarith⟩,0,le_rfl,by simp⟩
  have hb := ha.trans hab
  obtain ⟨q,hl,hu⟩ := exists_rat_btwn (div_lt_div_of_pos_left hw ha hab)
  have hq : 0 < (q : ℝ) := (div_pos hw hb).trans hl
  have h1 : a < w / (q : ℝ) :=
    (lt_div_iff₀ hq).mpr (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hu)
  have h2 : w / (q : ℝ) < b :=
    (div_lt_iff₀ hq).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hb).mp hl)
  exact ⟨w/(q:ℝ),⟨h1,h2⟩,q,Rat.cast_nonneg.mp hq.le,div_div_cancel₀ hw.ne'⟩

theorem rat_shift_near {a b w x δ : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w)
    (hx : x ∈ Set.Icc a b) (hδ : 0 < δ) :
    ∃ r ∈ Set.Icc a b, dist r x < δ ∧ ∃ q : ℚ, 0 ≤ q ∧ w/r = q := by
  have h : max a (x-δ) < min b (x+δ) := by
    exact max_lt (lt_min hab (by linarith [hx.1]))
      (lt_min (by linarith [hx.2]) (by linarith))
  obtain ⟨r,⟨hl,hu⟩,hr⟩ := rat_shift_between (ha.trans_le (le_max_left _ _)) h hw
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hl
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hu
  refine ⟨r,⟨h1.le,h3.le⟩,?_,hr⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

variable (F : Fontaine p) (J : F.A → ℝ → Prop) (g : ℝ → ℝ) (hg : Continuous g)
  {w a b : ℝ} (hw : 0 ≤ w) (ha : 0 < a) (hab : a < b)
  (hpiv : ∃ L, RealPivots F J w a b L)
  (h : ∀ q : ℚ, 0 ≤ q → ∀ U : F.A, SymStep.RationalShift F q U → IsLeast {x | J U x} (g q))

include hg hw ha hab hpiv h in
theorem curve_eq_closed {r : ℝ} (hr : r ∈ Set.Icc a b) : g (w/r) = curve F J w a b r := by
  have hc : RealPivots F J w a b (curve F J w a b) := Classical.epsilon_spec hpiv
  have hg' : ContinuousOn (fun x => g (w/x)) (Set.Icc a b) :=
    hg.comp_continuousOn (continuousOn_const.div continuousOn_id
      (fun _ hx => (ha.trans_le hx.1).ne'))
  by_contra hn
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousWithinAt_iff.mp ((hg'.sub hc.1) r hr)
    _ (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨x,hx,hd,q,hq,he⟩ := rat_shift_near ha hab hw hr hδ
  obtain ⟨U,hU⟩ := SymStep.shift_exists F q hq
  have hu : VExact p.val (F.atShift 0 U) (w/x/2) := by
    simpa only [he,pow_zero,one_mul] using hU.2 0
  have ht : g (w/x) = curve F J w a b x := by
    rw [he]
    exact (h q hq U hU).isGLB.unique (hc.2 x hx U hU.1 hu)
  have hm' := hm hx hd
  simp only [Real.dist_eq,Pi.sub_apply,ht,sub_self,zero_sub,abs_neg] at hm'
  exact lt_irrefl _ hm'

include hg hw ha hab hpiv h in
theorem curve_eq {r : ℝ} (hr : r ∈ Set.Ioo a b) : g (w/r) = curve F J w a b r :=
  curve_eq_closed F J g hg hw ha hab hpiv h (Set.Ioo_subset_Icc_self hr)

include hg hw ha hab h in
theorem curve_of_cells {s : ℂ_[p]} (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    {r : ℝ} (hr : r ∈ Set.Ioo a b) : g (w/r) = curve F J w a b r :=
  curve_eq F J g hg hw ha hab (cells F s hs J hj w a b ha hab hw) h hr

end
end Global366.GainLink
#print axioms Global366.GainLink.rat_shift_between
#print axioms Global366.GainLink.rat_shift_near
#print axioms Global366.GainLink.curve_eq_closed
#print axioms Global366.GainLink.curve_eq
#print axioms Global366.GainLink.curve_of_cells
