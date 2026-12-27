import RealApplication

/-! Algebraic consequences of the logarithmic Gram–Schmidt formula
(E2:GS). The expression gs is given explicitly, without asserting here
that it computes a volume for the geometric quotient metric. -/
namespace Global366.GainLink
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def gs (n : ℕ) (x : ℝ) (i : ℕ) :=
  (2*(i:ℝ)-n)*x - Real.log (n.choose i : ℝ)/2

def gram (n : ℕ) := ∑ i ∈ range (n+1), gs n 0 i

/-- Index b runs from zero, representing positive level b+1. -/
def levelsLog (n a t : ℕ) (x : ℝ) :=
  ∑ b ∈ range (3*n), ∑ i ∈ range (n+1),
    if b+1 ≤ Orders.order n a t i then gs n x i else 0

def flagSum (n : ℕ) (w x : ℝ) :=
  ∑ i ∈ range (n+1), w*((i:ℝ)-n/2)*gs n x i

theorem gram_eq (n : ℕ) :
    gram n = -(∑ i ∈ range (n+1), Real.log (n.choose i : ℝ))/2 := by
  simp only [gram,gs,mul_zero,zero_sub,sum_neg_distrib,← sum_div,neg_div]

theorem gs_zero_symm {n i : ℕ} (hi : i ≤ n) : gs n 0 (n-i) = gs n 0 i := by
  simp only [gs,mul_zero,Nat.choose_symm hi]

/-- Reflection i ↦ n-i cancels the centered part of q against the
symmetric binomial logarithms. The middle term is included once. -/
theorem weighted_gram (n : ℕ) (a t : ℝ) :
    (∑ i ∈ range (n+1), Orders.q n a t i * gs n 0 i) = n*t*gram n := by
  let f (i : ℕ) := Orders.q n a t i * gs n 0 i
  have hr : (∑ i ∈ range (n+1), f (n-i)) = ∑ i ∈ range (n+1), f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (n+1)
  have h : (∑ i ∈ range (n+1), f i) + (∑ i ∈ range (n+1), f (n-i)) =
      2*(n*t)*gram n := by
    rw [← sum_add_distrib,gram,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold f
    rw [gs_zero_symm hi',Orders.q,Orders.q,Nat.cast_sub hi']
    ring
  rw [hr] at h
  change (∑ i ∈ range (n+1), f i) = _
  linarith only [h]

theorem weighted_gs (n : ℕ) (a t x : ℝ) :
    (∑ i ∈ range (n+1), Orders.q n a t i * gs n x i) =
      Orders.J n * a * x + n*t*gram n := by
  have he (i : ℕ) :
      Orders.q n a t i * gs n x i = Orders.q n a t i * (2*(i:ℝ)-n)*x +
        Orders.q n a t i * gs n 0 i := by
    unfold gs
    ring
  simp_rw [he]
  rw [sum_add_distrib,← sum_mul,Orders.weighted_sum,weighted_gram]

theorem flagSum_eq (n : ℕ) (w x : ℝ) :
    flagSum n w x = Orders.J n * (w*x) := by
  simpa only [flagSum,Orders.q,mul_zero,zero_add,zero_mul,add_zero,mul_assoc] using
    weighted_gs n w 0 x

theorem order_bound {n a t i : ℕ} (he : Even n) (ha : a ≤ 2) (ht : t ≤ 2)
    (hat : a ≤ 2*t) (hi : i ≤ n) : Orders.order n a t i ≤ 3*n := by
  have h1 : (a:ℝ) ≤ 2 := by exact_mod_cast ha
  have h2 : (t:ℝ) ≤ 2 := by exact_mod_cast ht
  have h3 : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hb : (Orders.order n a t i:ℝ) ≤ 3*n := by
    rw [Orders.order_cast he hat,Orders.q]
    nlinarith only [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast hb

theorem levelsLog_eq {n a t : ℕ} (he : Even n) (ha : a ≤ 2) (ht : t ≤ 2)
    (hat : a ≤ 2*t) (x : ℝ) :
    levelsLog n a t x = Orders.J n * a * x + n * (t:ℝ) * gram n := by
  rw [levelsLog,sum_comm,← weighted_gs]
  apply sum_congr rfl
  intro i hi
  have hb := order_bound he ha ht hat (Nat.le_of_lt_succ (mem_range.mp hi))
  have hs : (range (3*n)).filter (fun b => b+1 ≤ Orders.order n a t i) =
      range (Orders.order n a t i) := by
    ext b
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,hs,sum_const,card_range,nsmul_eq_mul,Orders.order_cast he hat]

end
end Global366.GainLink
#print axioms Global366.GainLink.gram_eq
#print axioms Global366.GainLink.gs_zero_symm
#print axioms Global366.GainLink.weighted_gram
#print axioms Global366.GainLink.weighted_gs
#print axioms Global366.GainLink.flagSum_eq
#print axioms Global366.GainLink.order_bound
#print axioms Global366.GainLink.levelsLog_eq
