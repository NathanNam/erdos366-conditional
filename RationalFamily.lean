import RationalTrial

/-! A strict failure persists with rational weights at every place.
    Normalize local-degree weights before summing the errors. Each
    rational prime costs at most one copy of the approximation error. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Profile366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type} [Field E] [NumberField E]
variable {x y : E} {T U : Family E} {S : Finset Nat.Primes} {ε : ℝ}

theorem score_error (h : Nonrational x y) (hm : MarkSupport x y S)
    (ht : allowed x y T) (hu : allowed x y U)
    (he : ∀ p v, net (T p v) ≤ net (U p v) + ε) :
    score T ≤ score U + S.card*ε := by
  have hp (p : Nat.Primes) : netAt T p ≤ netAt U p + ε := by
    calc
      netAt T p ≤ ∑ v : PPlace E p.val, v.place.weight * (net (U p v)+ε) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (he p v) (Place.weight_pos v.place).le
      _ = netAt U p + ε := by
        simp only [netAt,mul_add,sum_add_distrib,← sum_mul,sum_weights,one_mul]
  have hs := sum_le_sum (s:=S) (fun p _ => hp p)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  change gain S T ≤ gain S U + S.card*ε at hs
  rw [← score_eq_sum h hm ht,← score_eq_sum h hm hu] at hs
  linarith only [hs]

theorem fail_of_score_error (h : Nonrational x y) (hm : MarkSupport x y S)
    (ht : allowed x y T) (hu : allowed x y U)
    (he : ∀ p v, net (T p v) ≤ net (U p v) + ε) (hε : 0 < ε)
    (hgap : (S.card+1:ℝ)*ε ≤ score T-(mass*projective x y+Asource/2)) :
    ¬ estimate x y U := by
  rw [estimate_score,not_le]
  linarith only [score_error h hm ht hu he,hε,hgap]

/-- Simultaneously approximate the maximizing weights from below,
    keeping every flag and every coordinate unchanged. -/
theorem rationalApprox (hT : Maximizing x y T) (hε : 0 < ε) :
    ∃ U : Family E, allowed x y U ∧
      (∀ p v, (U p v).middle=false ∧ ∃ q : ℚ, (U p v).w = (q:ℝ)) ∧
      (∀ p v, (U p v).f=(T p v).f ∧ (U p v).s=(T p v).s ∧ (U p v).w ≤ (T p v).w) ∧
      ∀ p v, net (T p v) ≤ net (U p v) + ε := by
  choose U hu using (fun p v => rationalTrial (hT.1 p v).1 (hT.1 p v).2 (hT.2 p v).1 hε)
  refine ⟨U,?_,?_,?_,?_⟩
  · intro p v
    exact ⟨(hu p v).1,(hu p v).2.1⟩
  · intro p v
    exact ⟨(hu p v).2.2.1,(hu p v).2.2.2.1⟩
  · intro p v
    obtain ⟨_,_,_,_,hw,_,hf,hs,_⟩ := hu p v
    exact ⟨hf,hs,hw⟩
  · intro p v
    obtain ⟨_,_,_,_,_,he,_⟩ := hu p v
    exact sub_le_iff_le_add.mp he.le

theorem rationalFamily (h : Nonrational x y) (hm : MarkSupport x y S)
    (hT : Maximizing x y T) (hf : ¬ estimate x y T) :
    ∃ U : Family E, allowed x y U ∧
      (∀ p v, (U p v).middle=false ∧ ∃ q : ℚ, (U p v).w = (q:ℝ)) ∧ ¬ estimate x y U := by
  rw [estimate_score,not_le] at hf
  let δ := score T-(mass*projective x y+Asource/2)
  have hd : 0 < δ := sub_pos.mpr hf
  have hk : 0 < (S.card:ℝ)+1 := by positivity
  have hε := div_pos hd hk
  obtain ⟨U,hu,hr,_,he⟩ := rationalApprox hT hε
  exact ⟨U,hu,hr,fail_of_score_error h hm hT.1 hu he hε
    (le_of_eq (mul_div_cancel₀ δ hk.ne'))⟩

end
end Global366
#print axioms Global366.score_error
#print axioms Global366.fail_of_score_error
#print axioms Global366.rationalApprox
#print axioms Global366.rationalFamily
