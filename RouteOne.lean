import Absolute

/-! The only mathematical comparison assumption is stated on polynomial
root families. The separate Scan input is the earlier external search. -/
namespace Read366
open Profile366 Weighted93

theorem all_regular (q : Comparison) {a b : ℕ}
    (ha : 36 ≤ a) (h : Neighbours a b) (w : Plan) :
    mass/2 * localSum a b w - Profile366.contact/2 ≤
      mass/2 * arch a b + (Spectral93.C+Spectral93.Dplus)/2 :=
  applyComparison q atTwoComplete atThreeComplete ha h w

theorem captured (q : Comparison) {a b : ℕ} (h : Neighbours a b) :
    a ≤ 2^60 ∨ weight a < 2^186 := by
  rcases le_or_gt a (2^60) with small|large
  · exact Or.inl small
  have he := all_regular q (by omega) h (usePlan a)
  refine Or.inr (lt_of_not_ge ?_)
  intro hbad
  have v := violation large.le h.2.2.2.2 (by rw [no_penalty h,mul_one]; exact hbad)
  unfold excess mass at v
  unfold mass at he
  linarith only [v,he]

theorem both_directions (q : Comparison) (scan : Weighted93.Scan)
    {a b : ℕ} (h : Neighbours a b) : (a=8 ∧ b=9) ∨ (a=12167 ∧ b=12168) := by
  have v := captured q h
  obtain ⟨x,y,z,hx,hy,hz,sf,ha,hw⟩ := cube_full_factors h.1 h.2.2.1
  obtain ⟨_,hb,_,h2,adj⟩ := h
  rw [hw,ha] at v
  rw [ha] at adj ⊢
  exact scan x y z b hx hy hz hb sf h2 adj (v.imp_right (fun t => t.le))

theorem from_comparison (q : Comparison) (scan : Weighted93.Scan) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  Read366.original q atTwoComplete atThreeComplete scan

theorem route_one (spectral : Absolute) (scan : Weighted93.Scan) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  from_comparison (specialize spectral) scan

end Read366
#check Read366.atTwoComplete
#check Read366.atThreeComplete
#check Read366.highRow
#check Read366.all_regular
#check Read366.captured
#check Read366.both_directions
#check Read366.from_comparison
#check Read366.route_one
#print axioms Read366.all_regular
#print axioms Read366.captured
#print axioms Read366.both_directions
#print axioms Read366.from_comparison
#print axioms Read366.route_one
