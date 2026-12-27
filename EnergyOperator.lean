import EnergyPresentation

/-! A uniform bound for the archimedean packet matrix. The sum of its
squared Frobenius norms over all embeddings bounds the squared operator
norm at each embedding. This gives existence without an optimal constant. -/
namespace Global366.SlotEnergy
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K]
  {P S : Type} [Fintype P] [Fintype S]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

theorem dualSquare_ge (w : Coord n S → ℂ) :
    (∑ k, ‖w k‖^2) ≤ dualSquare w := by
  rw [Fintype.sum_sum_type, dualSquare]
  refine add_le_add (sum_le_sum ?_) le_rfl
  intro i _
  have hi : 1 ≤ (n.choose i.val : ℝ) := by
    exact_mod_cast (show 1 ≤ n.choose i.val from Nat.choose_pos (Nat.le_of_lt_succ i.isLt))
  exact le_mul_of_one_le_left (sq_nonneg _) hi

variable (r : RowSystem K P S n q f)

def rowSquare (τ : K →ₐ[ℚ] ℂ) (j : P) :=
  ∑ k, ‖euclideanRow (r.packetRows j) τ k‖^2

theorem rowSquare_nonneg (τ : K →ₐ[ℚ] ℂ) (j : P) : 0 ≤ rowSquare r τ j :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem evalRow_sq_le (τ : K →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) (j : P) :
    ‖evalRow r τ w j‖^2 ≤ rowSquare r τ j * dualSquare w := by
  let a := euclideanRow (r.packetRows j) τ
  have ht : ‖evalRow r τ w j‖ ≤ ∑ k, ‖a k‖ * ‖w k‖ := by
    simpa only [evalRow, a, norm_mul] using norm_sum_le univ (fun k => a k * w k)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    ((sum_mul_sq_le_sq_mul_sq univ (fun k => ‖a k‖) (fun k => ‖w k‖)).trans
      (mul_le_mul_of_nonneg_left (dualSquare_ge w) (rowSquare_nonneg r τ j)))

def operatorConst : ℝ :=
  Real.sqrt (max 1 (∑ τ, ∑ j, rowSquare r τ j))

theorem operator_bound : OperatorBound r (operatorConst r) := by
  refine ⟨Real.one_le_sqrt.mpr (le_max_left ..), ?_⟩
  intro τ w
  have ht : (∑ j, rowSquare r τ j) ≤ ∑ σ, ∑ j, rowSquare r σ j :=
    single_le_sum (f := fun σ => ∑ j, rowSquare r σ j)
      (fun σ _ => sum_nonneg fun j _ => rowSquare_nonneg r σ j) (mem_univ τ)
  have hw : 0 ≤ dualSquare w :=
    (sum_nonneg fun _ _ => sq_nonneg _).trans (dualSquare_ge w)
  rw [operatorConst, Real.sq_sqrt (le_trans zero_le_one (le_max_left ..))]
  refine (sum_le_sum fun j _ => evalRow_sq_le r τ w j).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (ht.trans (le_max_right ..)) hw

theorem operator_exists : ∃ Λ : ℝ, OperatorBound r Λ :=
  ⟨operatorConst r, operator_bound r⟩

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.dualSquare_ge
#print axioms Global366.SlotEnergy.rowSquare_nonneg
#print axioms Global366.SlotEnergy.evalRow_sq_le
#print axioms Global366.SlotEnergy.operator_bound
#print axioms Global366.SlotEnergy.operator_exists
