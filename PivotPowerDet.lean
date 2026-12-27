import PivotMultiply
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Determinant of the degree n substitution over an arbitrary commutative
ring. Cancellation takes place over R[X], where X is always regular. -/
namespace Global366.SymStep
open Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {R : Type*} [CommRing R]

def powerMatrix (n : ℕ) (a b c d : R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i l => entry n i.val l.val a b c d

theorem powerMatrix_mul (n : ℕ) (a b c d e f g h : R) :
    powerMatrix n a b c d * powerMatrix n e f g h =
      powerMatrix n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  ext i l
  simp only [Matrix.mul_apply,powerMatrix,Matrix.of_apply]
  rw [entry_mul n i.val l.val a b c d e f g h (Nat.lt_succ_iff.mp i.isLt)]
  exact Fin.sum_univ_eq_sum_range (fun j => entry n i.val j a b c d * entry n j l.val e f g h) _

private theorem lower_entry (n i l : ℕ) (a b d : R) :
    entry n i l a b 0 d = ∑ h ∈ range (i+1),
      if l = h then (a^h*b^(i-h)*i.choose h)*d^(n-i) else 0 := by
  unfold entry
  refine sum_congr rfl fun h _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp
  · intro k _ hk
    simp [zero_pow hk]

private theorem diag_product (n : ℕ) (a d : R) :
    (∏ i : Fin (n+1), a^i.val*d^(n-i.val)) = (a*d)^(n*(n+1)/2) := by
  have h : (∑ i ∈ range (n+1), i) = n*(n+1)/2 := by
    rw [sum_range_id,Nat.add_sub_cancel,Nat.mul_comm]
  have hr : (∑ i ∈ range (n+1), (n-i)) = n*(n+1)/2 := by
    simpa only [Nat.add_sub_cancel] using (sum_range_reflect (fun j => j) (n+1)).trans h
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i => i),Fin.sum_univ_eq_sum_range (fun i => n-i),
      h,hr,mul_pow]

theorem powerMatrix_upper (n : ℕ) (a c d : R) :
    (powerMatrix n a 0 c d).det = (a*d)^(n*(n+1)/2) := by
  have ht : (powerMatrix n a 0 c d).IsUpperTriangular := by
    intro i l hil
    exact entry_triangular n i.val l.val a c d hil
  rw [Matrix.det_of_isUpperTriangular ht]
  simp only [powerMatrix,Matrix.of_apply,entry_diag]
  exact diag_product n a d

theorem powerMatrix_lower (n : ℕ) (a b d : R) :
    (powerMatrix n a b 0 d).det = (a*d)^(n*(n+1)/2) := by
  have ht : (powerMatrix n a b 0 d).IsLowerTriangular := by
    intro i l hil
    have h : i.val < l.val := hil
    rw [powerMatrix,Matrix.of_apply,lower_entry]
    apply sum_eq_zero
    intro k hk
    have h' := mem_range.mp hk
    exact ite_eq_right (show l.val ≠ k by omega)
  rw [Matrix.det_of_isLowerTriangular _ ht,← diag_product]
  refine prod_congr rfl fun i _ => ?_
  rw [powerMatrix,Matrix.of_apply,lower_entry,
      sum_eq_single_of_mem i.val (mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro k _ hk
    exact ite_eq_right (Ne.symm hk)

private theorem regular_det (n : ℕ) (a b c d : R) (ha : IsRegular a) :
    (powerMatrix n a b c d).det = (a*d-b*c)^(n*(n+1)/2) := by
  have hm := congrArg Matrix.det (powerMatrix_mul n a b c d 1 (-b) 0 a)
  rw [Matrix.det_mul,powerMatrix_lower,one_mul,
      show a*1+b*0 = a by ring,show a*(-b)+b*a = 0 by ring,
      show c*1+d*0 = c by ring,show c*(-b)+d*a = a*d-b*c by ring,
      powerMatrix_upper,mul_pow,mul_comm (a^(n*(n+1)/2))] at hm
  exact (ha.right.pow _) hm

theorem powerMatrix_det (n : ℕ) (a b c d : R) :
    (powerMatrix n a b c d).det = (a*d-b*c)^(n*(n+1)/2) := by
  have h := congrArg (evalRingHom a) (regular_det n X (C b) (C c) (C d) isRegular_X)
  have hm : (powerMatrix n X (C b) (C c) (C d)).map (evalRingHom a) =
      powerMatrix n a b c d := by
    ext i l
    rw [Matrix.map_apply,powerMatrix,powerMatrix,Matrix.of_apply,Matrix.of_apply,entry_map]
    simp
  have hm' : (evalRingHom a).mapMatrix (powerMatrix n X (C b) (C c) (C d)) =
      powerMatrix n a b c d := hm
  rw [RingHom.map_det,hm',map_pow,map_sub,map_mul,map_mul] at h
  simpa using h

end
end Global366.SymStep
#print axioms Global366.SymStep.powerMatrix_mul
#print axioms Global366.SymStep.powerMatrix_upper
#print axioms Global366.SymStep.powerMatrix_lower
#print axioms Global366.SymStep.powerMatrix_det
