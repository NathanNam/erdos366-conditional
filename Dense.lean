import LiftShift93
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The infimum of a joint reading at a realizable shift and its continuous
    extension. The comparison also works at both endpoints and weight zero. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p)

def RealPivots (J : F.A → ℝ → Prop) (w a b : ℝ) (L : ℝ → ℝ) : Prop :=
  ContinuousOn L (Set.Icc a b) ∧
  ∀ r ∈ Set.Icc a b, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
    IsGLB {z | J U z} (L r)

variable {J : F.A → ℝ → Prop} {w a b : ℝ} {g L : ℝ → ℝ}

/-- The base frequency itself can be irrational. It is the shift w/r
    that is chosen rational before applying the lift. -/
theorem realizable_between (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ r ∈ Set.Ioo a b, LiftShift93.Realizable F 0 (w/r) := by
  rcases hw.eq_or_lt with e|hw
  · subst w
    refine ⟨(a+b)/2,⟨by linarith,by linarith⟩,?_⟩
    simpa using LiftShift93.rational F 0 0 le_rfl
  have hb := ha.trans hab
  obtain ⟨q,hl,hu⟩ := exists_rat_btwn (div_lt_div_of_pos_left hw ha hab)
  have hq : 0 < (q : ℝ) := (div_pos hw hb).trans hl
  have h1 : a < w / (q : ℝ) :=
    (lt_div_iff₀ hq).mpr (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hu)
  have h2 : w / (q : ℝ) < b :=
    (div_lt_iff₀ hq).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hb).mp hl)
  refine ⟨w/(q:ℝ),⟨h1,h2⟩,?_⟩
  rw [div_div_cancel₀ hw.ne']
  exact LiftShift93.rational F 0 q (Rat.cast_nonneg.mp hq.le)

theorem realizable_near (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w)
    {x δ : ℝ} (hx : x ∈ Set.Icc a b) (hδ : 0 < δ) :
    ∃ r ∈ Set.Icc a b, dist r x < δ ∧ LiftShift93.Realizable F 0 (w/r) := by
  have h : max a (x-δ) < min b (x+δ) := by
    exact max_lt (lt_min hab (by linarith [hx.1]))
      (lt_min (by linarith [hx.2]) (by linarith))
  obtain ⟨r,⟨hl,hu⟩,hr⟩ := realizable_between F (ha.trans_le (le_max_left _ _)) h hw
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hl
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hu
  refine ⟨r,⟨h1.le,h3.le⟩,?_,hr⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem pivot_le (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w)
    (hg : ContinuousOn g (Set.Icc a b)) (hL : RealPivots F J w a b L)
    (lower : ∀ r ∈ Set.Icc a b, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
      ∀ z, J U z → g r ≤ z) :
    ∀ x ∈ Set.Icc a b, g x ≤ L x := by
  intro x hx
  by_contra! hn
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousWithinAt_iff.mp ((hg.sub hL.1) x hx)
    _ (sub_pos.mpr hn)
  obtain ⟨r,hr,hd,U,ht,hu⟩ := realizable_near F ha hab hw hx hδ
  have h : g r ≤ L r := (hL.2 r hr U ht hu).2 (fun z hz => lower r hr U ht hu z hz)
  have he := hm hr hd
  rw [Real.dist_eq,Pi.sub_apply,Pi.sub_apply,abs_lt] at he
  linarith

theorem pivot_integral (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w)
    (hg : ContinuousOn g (Set.Icc a b)) (hL : RealPivots F J w a b L)
    (lower : ∀ r ∈ Set.Icc a b, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
      ∀ z, J U z → g r ≤ z) :
    (∫ r in a..b, g r) ≤ ∫ r in a..b, L r :=
  intervalIntegral.integral_mono_on hab.le (hg.intervalIntegrable_of_Icc hab.le)
    (hL.1.intervalIntegrable_of_Icc hab.le) (pivot_le F ha hab hw hg hL lower)

theorem pivot_unique (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w)
    (hg : RealPivots F J w a b g) (hL : RealPivots F J w a b L) :
    Set.EqOn g L (Set.Icc a b) := by
  intro x hx
  exact le_antisymm
    (pivot_le F ha hab hw hg.1 hL (fun r hr U ht hu _ h => (hg.2 r hr U ht hu).1 h) x hx)
    (pivot_le F ha hab hw hL.1 hg (fun r hr U ht hu _ h => (hL.2 r hr U ht hu).1 h) x hx)

end
end Global366
#print axioms Global366.realizable_near
#print axioms Global366.pivot_le
#print axioms Global366.pivot_integral
#print axioms Global366.pivot_unique
