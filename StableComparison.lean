import Stability
import DirectComparison
import LowerSlope
import Rescaling

/-! One fixed profile, the upper reflection sign and the exact stability
test over all projective lines. The stable comparison is an explicit
remaining hypothesis. The unrestricted-weight passage is proved. -/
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

/-- The two inequalities of W-slope for a constant nonrational mark.
The mark is never the rational flag, so the cross contact and Bα vanish.
We give the formula in depth units before subtracting Cprime/2. -/
theorem slope_window (h : Nonrational x y) (ht : Wdata x y T)
    (p : Nat.Primes) (v : PPlace E p.val) :
    direct (prism p) (T p v).s 0 * Real.log p.val ≤
      (D (T p v) + (T p v).w*Bsource/2) * Real.log p.val ∧
    (D (T p v) + (T p v).w*Bsource/2) * Real.log p.val ≤
      mass*contactAt (T p v).f p v x y + Cprime p := by
  have hf := ht.1 p v
  constructor
  · rw [fitted_direct hf]
    exact mul_le_mul_of_nonneg_right (lowerSlope _ hf.1.choose_spec.2.1 hf.2.1)
      (Real.log_natCast_nonneg _)
  · have hc := column_at (T p v).f h ht p v
    have he : sameLine (T p v).f (T p v).f := mul_comm _ _
    rw [signedWeight,ite_eq_left he] at hc
    linarith only [hc]

/-- The stable source inequality with L and the order profile fixed,
written as the sum of the gains minus the flag fees. -/
def StableComparison : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (x y : E), Nonrational x y → ∀ T : Family E, Wdata x y T → Stable x y T →
    (∑' p, (sourceGain T p - sourceCost T p)) ≤ Rsource * projective x y + Asource/2

theorem stable_comparison_iff : Wcapped ↔ StableComparison := by
  rw [Wcapped_iff,spectral_iff]
  have he {K : Type} [Field K] [NumberField K] {u v : K} {U : Family K}
      (h : Nonrational u v) (ht : Wdata u v U) :
      (∑' p, (sourceGain U p - sourceCost U p)) = score U :=
    ((gain_summable h ht).hasSum.sub (cost_sum ht)).tsum_eq
  constructor
  · intro q E _ _ _ x y h T ht _
    rw [he h ht,Rsource_eq]
    exact estimate_score.mp (q E x y h T ht)
  · intro q E _ _ _ x y h T ht
    by_cases hs : Stable x y T
    · have hb := q E x y h T ht hs
      rw [he h ht,Rsource_eq] at hb
      exact estimate_score.mpr hb
    exact unstable_estimate h ht hs

/-- A test which violates the inequality after restriction is
strictly inside the flag half-mass constraint. -/
theorem failure_inside [IsGalois ℚ E] (h : Nonrational x y) (hu : allowed x y T)
    (hf : ¬ estimate x y T) :
    Stable x y T ∧ ∀ a : Flag, excessMass a T < 23/20 ∧ ¬paid T a := by
  obtain ⟨S,hs⟩ := markSupport_exists x y h
  have hw := allowed_data hs hu
  have he := narrow_of_failure h hu hf
  exact ⟨(stable_iff h hw).mpr (fun a => (he a).le.trans (by norm_num [mass])),
    fun a => ⟨he a,fun hp => hf (estimate_paid h hw a hp)⟩⟩

/-- A maximizing family is a witness for the mark, and needs
only the direct order. All estimates outside this region are proved. -/
def PeakComparison : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (z : E),
    Nonrational 1 z → z^2 ≠ -1 →
    ∀ T : Family E, Maximizing 1 z T → Stable 1 z T →
    (∀ a : Flag, excessMass a T < 23/20 ∧ ¬paid T a) →
    estimate 1 z T

theorem peak_comparison_iff : Wcapped ↔ PeakComparison := by
  rw [comparison_iff]
  constructor
  · intro q E _ _ _ z hn _ T hm _ _
    exact (maximizing_iff hn hm).mp (q E 1 z hn)
  · intro q E _ _ _ x y h
    obtain ⟨hn,he⟩ := normalize_mark h
    apply he.mp
    by_cases hz : (y/x)^2 = -1
    · exact gaussianMark hz
    obtain ⟨T,hm⟩ := maximizing_exists hn
    apply (maximizing_iff hn hm).mpr
    by_contra hf
    obtain ⟨hs,hu⟩ := failure_inside hn hm.1 hf
    exact hf (q E _ hn hz T hm hs hu)

theorem stable_erdos (q : StableComparison) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  erdos366_of_Wcapped (stable_comparison_iff.mpr q) scan

end
end Global366
#print Global366.StableComparison
#print Global366.PeakComparison
#print axioms Global366.slope_window
#print axioms Global366.stable_comparison_iff
#print axioms Global366.failure_inside
#print axioms Global366.peak_comparison_iff
#print axioms Global366.stable_erdos
