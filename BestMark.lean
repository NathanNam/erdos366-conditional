import BestPlace
import HeightMinimum
import FiniteReduction

/-! A single attained extremum for each mark. The set of relevant
primes depends only on the mark. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {x y : E} {T : Family E} {S : Finset Nat.Primes}

def peakAt (x y : E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight * localTop x y p v

def peak (x y : E) := ∑' p, peakAt x y p

theorem best_mark (h : Nonrational x y) :
    ∃ U : Family E, allowed x y U ∧ peakAt x y = netAt U ∧
      peak x y = score U + Profile366.contact/2 ∧
      ∀ T : Family E, Wdata x y T → score T ≤ score U := by
  choose U hu using (fun p v => top_attained h p v)
  have ha : allowed x y U := fun p v => ⟨(hu p v).1,(hu p v).2.1⟩
  obtain ⟨S,hm⟩ := markSupport_exists x y h
  have hw := allowed_data hm ha
  have he : peakAt x y = netAt U := by
    funext p
    apply sum_congr rfl
    intro v _
    rw [(hu p v).2.2.1]
  refine ⟨U,ha,he,?_,fun T ht => score_mono h ht hw (fun p v =>
    (hu p v).2.2.2 _ (ht.1 p v))⟩
  rw [peak,he,(score_sum h hw).tsum_eq]

theorem peak_finite (h : Nonrational x y) (hm : MarkSupport x y S) :
    (∀ p ∉ S, peakAt x y p = 0) ∧ peak x y = ∑ p ∈ S, peakAt x y p := by
  obtain ⟨U,ha,he,-⟩ := best_mark h
  have hz : ∀ p ∉ S, peakAt x y p = 0 := by
    intro p hp
    simp [he,netAt,fun v => (outside_zero hm ha p hp v).2]
  exact ⟨hz,tsum_eq_sum hz⟩

def markBound (x y : E) :=
  peak x y ≤ mass * projective x y + (Asource + Profile366.contact)/2

theorem mark_iff (h : Nonrational x y) :
    markBound x y ↔ ∀ T : Family E, Wdata x y T → estimate x y T := by
  obtain ⟨U,ha,-,he,hmax⟩ := best_mark h
  obtain ⟨S,hm⟩ := markSupport_exists x y h
  rw [markBound,he]
  constructor
  · intro hb T ht
    apply estimate_score.mpr
    exact (hmax T ht).trans (by linarith only [hb])
  · intro hb
    linarith only [estimate_score.mp (hb U (allowed_data hm ha))]

def MarkComparison : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (x y : E),
    Nonrational x y → markBound x y

theorem comparison_iff : Wcapped ↔ MarkComparison := by
  rw [Wcapped_iff,spectral_iff]
  exact ⟨fun q E _ _ _ x y h => (mark_iff h).mpr (q E x y h),
    fun q E _ _ _ x y h => (mark_iff h).mp (q E x y h)⟩

theorem mark_low (h : Nonrational x y) (hp : peak x y ≤ -0.0633) :
    markBound x y := by
  rw [markBound,mass,Asource_eq,Profile366.contact]
  linarith only [fee_lower,Spectral93.log_three.1,hp,height_min h]

theorem mark_nonpos (hh : 1/3 ≤ projective x y) (hp : peak x y ≤ 0) :
    markBound x y := by
  rw [markBound,mass,Asource_eq,Profile366.contact]
  linarith only [fee_lower,hp,hh]

theorem mark_erdos (q : MarkComparison) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  erdos366_of_Wcapped (comparison_iff.mpr q) scan

end
end Global366
#print Global366.MarkComparison
#print axioms Global366.best_mark
#print axioms Global366.peak_finite
#print axioms Global366.mark_iff
#print axioms Global366.comparison_iff
#print axioms Global366.mark_low
#print axioms Global366.mark_nonpos
#print axioms Global366.mark_erdos
