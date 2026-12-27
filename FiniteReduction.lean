import MarkSupport
import RestrictWeights

/-! For each fixed mark only a fixed finite set can contribute at
admissible restricted weights. Prove the equivalence, including
the direction that extends any finite family by zero-weight charts. -/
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

def allowed (x y : E) (T : Family E) : Prop :=
  ∀ p v, Fits (T p v) (atPlace p v x) (atPlace p v y) ∧ permitted (T p v)

theorem outside_zero (hm : MarkSupport x y S) (hu : allowed x y T)
    (p : Nat.Primes) (hp : p ∉ S) (v : PPlace E p.val) :
    (T p v).w = 0 ∧ net (T p v) = 0 := by
  obtain ⟨h5,hf⟩ := hm p hp
  obtain ⟨fit,per⟩ := hu p v
  obtain ⟨hd,hc⟩ := hf v _ fit
  have hw := unit_permitted per h5 fit.2.1 hc
  have hg := gain_place_zero h5 fit hw hd
  simp only [Cprime_tail h5,zero_div,sub_zero] at hg
  exact ⟨hw,by simpa only [net,hw,zero_mul,sub_zero] using hg⟩

theorem allowed_data (hm : MarkSupport x y S) (hu : allowed x y T) : Wdata x y T :=
  ⟨fun p v => (hu p v).1,S,fun p hp v => (outside_zero hm hu p hp v).1⟩

theorem score_eq_sum (h : Nonrational x y) (hm : MarkSupport x y S) (hu : allowed x y T) :
    score T + Profile366.contact/2 = gain S T := by
  have he : ∀ p ∉ S, netAt T p = 0 := by
    intro p hp
    simp [netAt,fun v => (outside_zero hm hu p hp v).2]
  exact (score_sum h (allowed_data hm hu)).unique (hasSum_sum_of_ne_finset_zero he)

theorem excess_eq_sum (hm : MarkSupport x y S) (hu : allowed x y T) (a : Flag) :
    excessMass a T = ∑ p ∈ S, excessAt a T p := by
  have he : ∀ p ∉ S, excessAt a T p = 0 := by
    intro p hp
    simp [excessAt,signedWeight,fun v => (outside_zero hm hu p hp v).1]
  exact (excess_sum a (allowed_data hm hu)).unique (hasSum_sum_of_ne_finset_zero he)

theorem excess_nonpos (h : Nonrational x y) (hu : allowed x y T) (a : Flag)
    (htall : Bsource/2 ≤ flagHeight a) : excessMass a T ≤ 0 := by
  obtain ⟨S,hm⟩ := markSupport_exists x y h
  rw [excess_eq_sum hm hu]
  apply sum_nonpos
  intro p _
  apply sum_nonpos
  intro v _
  apply mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos v.place).le
  unfold signedWeight
  split
  · next he =>
      have hz : (T p v).w = 0 := by
        by_contra hn
        rw [same_height he] at htall
        exact (not_lt_of_ge htall) (((hu p v).2.resolve_left hn).1)
      rw [hz,zero_mul]
  · exact neg_nonpos.mpr (mul_nonneg (hu p v).1.2.1 (Real.log_natCast_nonneg _))

theorem narrow_of_failure (h : Nonrational x y) (hu : allowed x y T)
    (fail : ¬estimate x y T) (a : Flag) : excessMass a T < 23/20 := by
  by_cases hs : flagHeight a < Bsource/2
  · obtain ⟨_,hm⟩ := markSupport_exists x y h
    exact lt_of_not_ge (fun he => fail (short_concentrated h (allowed_data hm hu) a hs he))
  exact lt_of_le_of_lt (excess_nonpos h hu a (le_of_not_gt hs)) (by norm_num)

/-- The remaining theorem on a fixed set of places. The finite set is
allowed to vary with the mark. Weights are still real. -/
def FiniteComparison : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (x y : E),
    Nonrational x y → ∀ S : Finset Nat.Primes, MarkSupport x y S →
      ∀ T : Family E, (∀ p ∈ S, ∀ v, Fits (T p v) (atPlace p v x) (atPlace p v y) ∧
        permitted (T p v)) →
      (∀ a : Flag, (∑ p ∈ S, excessAt a T p) < 23/20) →
      gain S T - Profile366.contact/2 ≤ mass * projective x y + Asource/2

theorem finite_iff : Wcapped ↔ FiniteComparison := by
  rw [Wcapped_iff,spectral_iff]
  constructor
  · intro q E _ _ _ x y h S hm T hf _
    choose t ht using (fitted_zero h)
    let U : Family E := fun p => if p ∈ S then T p else t p
    have hu : allowed x y U := by
      intro p v
      by_cases hp : p ∈ S
      · simpa only [U,ite_eq_left hp] using hf p hp v
      · rw [show U p = t p by simp [U,hp]]
        exact ⟨(ht p v).1,Or.inl (ht p v).2⟩
    have he : gain S U = gain S T := by
      apply sum_congr rfl
      intro p hp
      simp only [U,ite_eq_left hp]
    have hv := estimate_score.mp (q E x y h U (allowed_data hm hu))
    rw [← he, ← score_eq_sum h hm hu,add_sub_cancel_right]
    exact hv
  · intro q E _ _ _ x y h T ht
    obtain ⟨U,hu,hp,he⟩ := restrict_weights h ht
    have hf : allowed x y U := fun p v => ⟨hu.1 p v,hp p v⟩
    suffices estimate x y U from estimate_score.mpr (he.trans (estimate_score.mp this))
    by_contra hn
    obtain ⟨S,hm⟩ := markSupport_exists x y h
    have hb := q E x y h S hm U (fun p _ => hf p)
      (fun a => by rw [← excess_eq_sum hm hf]; exact narrow_of_failure h hf hn a)
    rw [← score_eq_sum h hm hf,add_sub_cancel_right] at hb
    exact hn (estimate_score.mpr hb)

theorem finite_bridge (q : FiniteComparison) : Read366.Absolute := bridge (finite_iff.mpr q)

theorem finite_erdos (q : FiniteComparison) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  erdos366_of_Wcapped (finite_iff.mpr q) scan

end
end Global366
#print Global366.FiniteComparison
#print axioms Global366.outside_zero
#print axioms Global366.score_eq_sum
#print axioms Global366.narrow_of_failure
#print axioms Global366.finite_iff
#print axioms Global366.finite_bridge
#print axioms Global366.finite_erdos
