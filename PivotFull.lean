import PivotPoint
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Block

/-! Full-list steps over an arithmetic ring. Nonvanishing after
evaluation suffices for the kernel calculation. Triangularity only
enters the separate assertion about reading off individual pivots. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {A : Type} [CommRing A] {P : Point p A}
variable {n : ℕ} {M N : Matrix (Fin (n+1)) (Fin (n+1)) A}

theorem full_vanish (h : P.θ N.det ≠ 0) (u : Fin (n+1) → A) :
    (∀ i, P.θ ((N *ᵥ u) i) = 0) ↔ ∀ i, P.θ (u i) = 0 := by
  have hdet : (N.map P.θ).det ≠ 0 := by rw [RingHom.map_det] at h; exact h
  have hiff : (N.map P.θ *ᵥ (P.θ ∘ u) = 0) ↔ (P.θ ∘ u = 0) :=
    ⟨Matrix.eq_zero_of_mulVec_eq_zero hdet,fun hz => by rw [hz,mulVec_zero]⟩
  simpa only [funext_iff,Pi.zero_apply,Function.comp_apply,RingHom.map_mulVec] using hiff

theorem full_factor (P : Point p A) (u : Fin (n+1) → A) :
    (∀ i, P.θ (u i) = 0) ↔ ∃ v : Fin (n+1) → A, u = P.ξ • v := by
  simp only [P.ker]
  constructor
  · intro h
    choose v hv using h
    exact ⟨v,funext hv⟩
  · rintro ⟨v,rfl⟩ i
    exact ⟨v i,rfl⟩

theorem full_kernel (h : P.θ N.det ≠ 0) (u : Fin (n+1) → A) :
    (∀ i, P.θ ((N *ᵥ u) i) = 0) ↔ ∃ v : Fin (n+1) → A, u = P.ξ • v :=
  (full_vanish h u).trans (full_factor P u)

variable {k : Fin (n+1) → ℕ} {f : A}

theorem row_scaled_det (hrow : ∀ i j, M i j = P.ξ^(k i) * N i j) :
    M.det = P.ξ^(∑ i, k i) * N.det := by
  have hm : M = Matrix.of fun i j => P.ξ^(k i) * N i j := Matrix.ext hrow
  rw [hm,Matrix.det_mul_column (fun i => P.ξ^(k i)),prod_pow_eq_pow_sum]

theorem divided_det (hrow : ∀ i j, M i j = P.ξ^(k i) * N i j)
    (hd : M.det = P.ξ^(∑ i, k i) * f) : N.det = f :=
  P.quotient_unique _ (row_scaled_det hrow) hd

/-- Precision one higher than the total order suffices after evaluation. -/
theorem divided_det_mod (hrow : ∀ i j, M i j = P.ξ^(k i) * N i j)
    (hd : P.ξ^((∑ i, k i)+1) ∣ M.det - P.ξ^(∑ i, k i) * f) :
    P.θ N.det = P.θ f := by
  have h := (P.next_iff (∑ i, k i) (x := M.det - P.ξ^(∑ i, k i)*f) (y := N.det-f)
    (by rw [row_scaled_det hrow,mul_sub])).mp hd
  rwa [map_sub,sub_eq_zero] at h

theorem full_next (hrow : ∀ i j, M i j = P.ξ^(k i) * N i j)
    (h : P.θ N.det ≠ 0) (u : Fin (n+1) → A) :
    (∀ i, P.ξ^(k i+1) ∣ (M *ᵥ u) i) ↔ ∃ v : Fin (n+1) → A, u = P.ξ • v := by
  rw [← full_kernel h]
  apply forall_congr'
  intro i
  apply P.next_iff
  simp only [Matrix.mulVec,dotProduct,hrow,mul_sum,mul_assoc]

theorem unit_exact (P : Point p A) (u : Aˣ) : VExact p.val (P.θ (u:A)) 0 := by
  rw [VExact,neg_zero,Real.rpow_zero]
  apply le_antisymm (P.small _)
  have h := mul_le_mul_of_nonneg_left (P.small (↑u⁻¹:A)) (norm_nonneg (P.θ (u:A)))
  rwa [← norm_mul,← map_mul,Units.mul_inv,map_one,norm_one,mul_one] at h

private theorem finite_exact {ι : Type} (s : Finset ι) (g : ι → ℂ_[p]) (v : ι → ℝ)
    (h : ∀ i ∈ s, VExact p.val (g i) (v i)) :
    VExact p.val (∏ i ∈ s, g i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact VExact.one
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem triangular_exact (htri : (N.map P.θ).IsLowerTriangular)
    (v : Fin (n+1) → ℝ) (h : ∀ i, VExact p.val (P.θ (N i i)) (v i)) :
    VExact p.val (P.θ N.det) (∑ i, v i) := by
  rw [show P.θ N.det = (N.map P.θ).det from P.θ.map_det N,
    Matrix.det_of_isLowerTriangular _ htri]
  exact finite_exact _ (fun i => P.θ (N i i)) v (fun i _ => h i)

/-- Other-slot factors at exponents (n+1)m contribute (n+1) times
the scalar increment. The finite set s comprises the other slots. -/
theorem other_exact {ι : Type} (P : Point p A) (n : ℕ) (s : Finset ι)
    (u : Aˣ) (y : ι → A) (m : ι → ℕ) (z : ι → ℝ)
    (hy : ∀ i ∈ s, VExact p.val (P.θ (y i)) (z i)) :
    VExact p.val (P.θ ((u:A) * ∏ i ∈ s, y i ^ ((n+1)*m i)))
      ((n+1:ℝ) * ∑ i ∈ s, z i * m i) := by
  have H := (unit_exact P u).mul (finite_exact s
    (fun i => P.θ (y i)^((n+1)*m i)) (fun i => (((n+1)*m i:ℕ):ℝ)*z i)
    (fun i hi => (hy i hi).pow _))
  rw [zero_add] at H
  rw [map_mul,map_prod,mul_sum]
  simp only [map_pow]
  convert H using 1
  refine sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

/-- Once the row divisions and determinant congruence are known, the
evaluated determinant and the new kernel follow without elimination. -/
theorem full_step {ι : Type} (s : Finset ι)
    (u : Aˣ) (y : ι → A) (m : ι → ℕ) (z : ι → ℝ)
    (hy : ∀ i ∈ s, VExact p.val (P.θ (y i)) (z i))
    (hrow : ∀ i j, M i j = P.ξ^(k i) * N i j)
    (hd : P.ξ^((∑ i, k i)+1) ∣ M.det -
      P.ξ^(∑ i, k i) * ((u:A) * ∏ i ∈ s, y i ^ ((n+1)*m i))) :
    VExact p.val (P.θ N.det) ((n+1:ℝ) * ∑ i ∈ s, z i * m i) ∧
    ∀ w, (∀ i, P.ξ^(k i+1) ∣ (M *ᵥ w) i) ↔ ∃ v : Fin (n+1) → A, w = P.ξ • v := by
  have he : VExact p.val (P.θ N.det) ((n+1:ℝ) * ∑ i ∈ s, z i * m i) := by
    rw [divided_det_mod hrow hd]
    exact other_exact P n s u y m z hy
  exact ⟨he,full_next hrow he.ne⟩

/-- When the evaluated matrix is lower triangular, its diagonal
valuations add to the same determinant valuation. -/
theorem full_pivot_sum {b : ℝ} (hd : VExact p.val (P.θ N.det) b)
    (htri : (N.map P.θ).IsLowerTriangular)
    (v : Fin (n+1) → ℝ) (h : ∀ i, VExact p.val (P.θ (N i i)) (v i)) :
    (∑ i, v i) = b :=
  (triangular_exact htri v h).unique hd

end
end Global366.SymStep
open Global366.SymStep
#print axioms full_vanish
#print axioms full_factor
#print axioms full_kernel
#print axioms row_scaled_det
#print axioms divided_det
#print axioms divided_det_mod
#print axioms full_next
#print axioms unit_exact
#print axioms triangular_exact
#print axioms other_exact
#print axioms full_step
#print axioms full_pivot_sum
