import PivotSubstitution

/-! Homogeneous substitution at a pair of linear forms proves the
composition law without assuming either matrix invertible. -/
namespace Global366.SymStep
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {R : Type*} [CommRing R]

theorem eval_entry (n i : ℕ) (a b c d x y : R) (hi : i ≤ n) :
    (a*x+b*y)^i * (c*x+d*y)^(n-i) =
      ∑ j ∈ range (n+1), entry n i j a b c d * x^j * y^(n-j) := by
  rw [add_pow,add_pow,sum_mul_sum]
  simp only [entry,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hs' := mem_range.mp hs
  have ht' := mem_range.mp ht
  rw [sum_eq_single_of_mem (s+t) (mem_range.mpr (show s+t < n+1 by omega))]
  · have hy : y^(n-(s+t)) = y^(i-s)*y^(n-i-t) := by
      rw [← pow_add,show i-s+(n-i-t) = n-(s+t) by omega]
    rw [ite_eq_left rfl,hy,pow_add]
    simp only [mul_pow]
    ring
  · intro j _ hj
    rw [ite_eq_right hj,zero_mul,zero_mul]

private theorem linear (a b e f g h : R) :
    C (a*e+b*g) * X + C (a*f+b*h) =
      C a * (C e*X+C f) + C b * (C g*X+C h) := by
  simp only [map_add,map_mul]
  ring

theorem entry_mul (n i l : ℕ) (a b c d e f g h : R) (hi : i ≤ n) :
    entry n i l (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) =
      ∑ j ∈ range (n+1), entry n i j a b c d * entry n j l e f g h := by
  rw [← coeff_entry,linear,linear,eval_entry n i _ _ _ _ _ _ hi,finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [← entry_map, mul_assoc, coeff_C_mul, coeff_entry]

/-- Every degree of a diagonal substitution stays diagonal. -/
theorem entry_diagonal (n i l : ℕ) (a d : R) :
    entry n i l a 0 0 d = if i = l then a^i * d^(n-i) else 0 := by
  rw [← coeff_entry]
  simp only [map_zero,zero_mul,zero_add,add_zero,mul_pow]
  rw [mul_right_comm,← map_pow,← map_pow,← map_mul,coeff_C_mul_X_pow]
  simp only [eq_comm (a:=l)]

theorem entry_one (n i l : ℕ) :
    entry n i l (1:R) 0 0 1 = if i = l then 1 else 0 := by
  simp [entry_diagonal]

/-- An inverse at rank two remains an inverse in degree n. -/
theorem inverse_sum (n i l : ℕ) (a b c d e f g h : R) (hi : i ≤ n)
    (ha : a*e+b*g = 1) (hb : a*f+b*h = 0) (hc : c*e+d*g = 0) (hd : c*f+d*h = 1) :
    (∑ j ∈ range (n+1), entry n i j a b c d * entry n j l e f g h) =
      if i = l then 1 else 0 := by
  rw [← entry_mul n i l a b c d e f g h hi,ha,hb,hc,hd,entry_one]

/-- The accumulated factors on column l are precisely those induced
by the final rank-two step diag(t,1). -/
theorem step_sum (n i l : ℕ) (a b c d t : R) (hl : l ≤ n) :
    (∑ j ∈ range (n+1), entry n i j a b c d * entry n j l t 0 0 1) =
      t^l * entry n i l a b c d := by
  rw [sum_eq_single_of_mem l (mem_range.mpr (Nat.lt_succ_iff.mpr hl))]
  · simp [entry_diagonal,mul_comm]
  · intro j _ hj
    simp [entry_diagonal,hj]

end Global366.SymStep
#print axioms Global366.SymStep.eval_entry
#print axioms Global366.SymStep.entry_mul
#print axioms Global366.SymStep.entry_diagonal
#print axioms Global366.SymStep.entry_one
#print axioms Global366.SymStep.inverse_sum
#print axioms Global366.SymStep.step_sum
