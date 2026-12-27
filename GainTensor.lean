import GainArch

/-! Euclidean minimization in adapted tensor coordinates for (E2:GS).
Block j has one coordinate per word with j copies of the first basis vector.
In decreasing monomial order, earlier monomials leave blocks j > i free.
The coordinate constraints below specify the minimization problem. The
geometric identification of an arbitrary quotient metric with this model
is a separate step. -/
namespace Global366.GainLink
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

abbrev Tensor (n : ℕ) := (j : Fin (n+1)) → Fin (n.choose j.val) → ℂ

variable {n i : ℕ}

def tensorEnergy (Y : Tensor n) := ∑ j, ∑ k, ‖Y j k‖^2

def tensorLength (Y : Tensor n) := Real.sqrt (tensorEnergy Y)

def Prescribed (i : ℕ) (D : ℂ) (Y : Tensor n) : Prop :=
  (∀ j : Fin (n+1), j.val < i → ∀ k, Y j k = 0) ∧
  (∀ j : Fin (n+1), j.val = i → ∑ k, Y j k = D)

def Admissible (i : ℕ) (L : ℝ) (Y : Tensor n) : Prop :=
  Prescribed i ((L:ℂ)^i * (L:ℂ)⁻¹^(n-i)) Y

theorem block_bound {m : ℕ} (v : Fin m → ℂ) :
    ‖∑ k, v k‖^2 ≤ (m:ℝ) * ∑ k, ‖v k‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ v) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) (fun k => ‖v k‖)

/-- The lower bound requires only the sum in the distinguished block. -/
theorem tensor_bound (Y : Tensor n) (j : Fin (n+1)) :
    ‖∑ k, Y j k‖ / Real.sqrt (n.choose j.val) ≤ tensorLength Y := by
  have hv := Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
  have hp : 0 < (n.choose j.val : ℝ) := by exact_mod_cast hv
  have hs : (∑ k, ‖Y j k‖^2) ≤ tensorEnergy Y :=
    single_le_sum (f := fun t => ∑ k, ‖Y t k‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,Real.sq_sqrt hp.le,div_le_iff₀ hp,mul_comm (tensorEnergy Y)]
  exact (block_bound (Y j)).trans (mul_le_mul_of_nonneg_left hs hp.le)

/-- The equal distribution is centered entirely on the prescribed block. -/
def spread (n i : ℕ) (D : ℂ) : Tensor n :=
  fun j _ => if j.val = i then D / (n.choose i : ℂ) else 0

theorem spread_prescribed (hi : i ≤ n) (D : ℂ) : Prescribed i D (spread n i D) := by
  constructor
  · intro j hj k
    exact ite_eq_right hj.ne
  · intro j hj
    have hp : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
    simp only [spread,ite_true,sum_const,card_univ,Fintype.card_fin,hj,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hp

theorem spread_energy (hi : i ≤ n) (D : ℂ) :
    tensorEnergy (spread n i D) = ‖D‖^2 / (n.choose i : ℝ) := by
  let r : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have hp : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  rw [tensorEnergy,sum_eq_single_of_mem r (mem_univ r)]
  · simp only [spread,r,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      norm_div,Complex.norm_natCast]
    field_simp
  · intro j _ hj
    have hn : j.val ≠ i := fun h => hj (Fin.ext h)
    simp [spread,hn]

theorem tensor_minimum (hi : i ≤ n) (D : ℂ) :
    IsLeast {r : ℝ | ∃ Y : Tensor n, Prescribed i D Y ∧ tensorLength Y = r}
      (‖D‖ / Real.sqrt (n.choose i)) := by
  constructor
  · refine ⟨spread n i D,spread_prescribed hi D,?_⟩
    rw [tensorLength,spread_energy hi,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  · rintro _ ⟨Y,hY,rfl⟩
    let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    have hb := tensor_bound Y j
    rw [hY.2 j rfl] at hb
    exact hb

theorem tensor_log_formula (hi : i ≤ n) {L : ℝ} (hL : 0 < L) :
    Real.log (L^i * L⁻¹^(n-i) / Real.sqrt (n.choose i)) = gs n (Real.log L) i := by
  have hp : 0 < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_inv,Real.log_sqrt hp.le,Nat.cast_sub hi,gs]
  ring

theorem tensor_least (hi : i ≤ n) {L : ℝ} (hL : 0 < L) :
    IsLeast {r : ℝ | ∃ Y : Tensor n, Admissible i L Y ∧ tensorLength Y = r}
      (Real.exp (gs n (Real.log L) i)) := by
  have hp : 0 < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hm := tensor_minimum hi ((L:ℂ)^i * (L:ℂ)⁻¹^(n-i))
  rw [norm_mul,norm_pow,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hL.le] at hm
  rw [← tensor_log_formula hi hL,Real.exp_log (by positivity)]
  exact hm

theorem tensor_log_least (hi : i ≤ n) {L : ℝ} (hL : 0 < L) :
    IsLeast {r : ℝ | ∃ Y : Tensor n, Admissible i L Y ∧ Real.log (tensorLength Y) = r}
      (gs n (Real.log L) i) := by
  have hm := tensor_least hi hL
  constructor
  · obtain ⟨Y,hY,he⟩ := hm.1
    exact ⟨Y,hY,by rw [he,Real.log_exp]⟩
  · rintro _ ⟨Y,hY,rfl⟩
    exact (Real.le_log_iff_exp_le
      ((Real.exp_pos _).trans_le (hm.2 ⟨Y,hY,rfl⟩))).mpr (hm.2 ⟨Y,hY,rfl⟩)

end
end Global366.GainLink
#print axioms Global366.GainLink.block_bound
#print axioms Global366.GainLink.tensor_bound
#print axioms Global366.GainLink.spread_prescribed
#print axioms Global366.GainLink.spread_energy
#print axioms Global366.GainLink.tensor_minimum
#print axioms Global366.GainLink.tensor_log_formula
#print axioms Global366.GainLink.tensor_least
#print axioms Global366.GainLink.tensor_log_least
