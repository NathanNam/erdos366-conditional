import BriefCells
import SourceArch

/-! The interval formula for the fixed real kernel. In each off-diagonal
pair m < l the reciprocal interval indexed by l is on the left. -/
namespace Global366.Fixed
open Finset Spectral93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def intervalA : ℝ :=
  (∑ m ∈ range 191,
    (diagonalSource (x (m+2)) (x (m+1)) (value m) -
      reflectionSource (x (m+2)) (x (m+1)) (value m) (x (m+2)) (x (m+1)) (value m))) +
  ∑ l ∈ range 191, ∑ m ∈ range l,
    (crossSource (x (l+2)) (x (l+1)) (value l) (x (m+2)) (x (m+1)) (value m) -
     reflectionSource (x (l+2)) (x (l+1)) (value l) (x (m+2)) (x (m+1)) (value m) -
     reflectionSource (x (m+2)) (x (m+1)) (value m) (x (l+2)) (x (l+1)) (value l))

private theorem square_sum (h : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ range n, ∑ l ∈ range n, h m l) =
    (∑ m ∈ range n, h m m) + ∑ l ∈ range n, ∑ m ∈ range l, (h l m + h m l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ,sum_add_distrib]
    simp only [sum_add_distrib] at ih
    rw [ih]
    ring

private theorem recip_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : x b ≤ x a :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)

private theorem recip_pos (m : ℕ) : 0 < x (m+2) := by
  unfold x
  positivity

private theorem recip_lt (m : ℕ) : x (m+2) < x (m+1) :=
  one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self (m+1))

theorem intervalA_eq : intervalA = cellA := by
  unfold intervalA cellA
  simp only [mul_sum,Finset.sum_div]
  rw [square_sum,← add_assoc,← sum_sub_distrib]
  congr 1
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    have ha := recip_pos m
    have hab := recip_lt m
    unfold diagonalSource reflectionSource
    rw [diagonal_eq ha hab,reflection_integral ha (ha.trans hab) ha hab.le]
    exact (same_interval _ _ _ hab.le).symm
  · apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro m hm
    have hml := mem_range.mp hm
    have ha := recip_pos l
    have hc := recip_pos m
    have hab := recip_lt l
    have hce := recip_lt m
    have hbc : x (l+1) ≤ x (m+2) := recip_le (by omega) (by omega)
    unfold crossSource reflectionSource
    rw [cross_integral hab.le hbc hce.le,reflection_integral ha (ha.trans hab) hc hce.le,
      reflection_integral hc (hc.trans hce) ha hab.le]
    exact (distinct_intervals _ _ _ _ _ _ hab.le hbc hce.le).symm

end
end Global366.Fixed

#print axioms Global366.Fixed.intervalA_eq
