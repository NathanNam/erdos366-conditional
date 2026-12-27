import GainTensor

/-! Gram–Schmidt distance in an adapted determinant-one basis with
arbitrary complex shear. The quotient constraints apply to the sum of
coordinates in each word block. Earlier monomials in decreasing order
have index strictly larger than i. -/
namespace Global366.GainLink
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {n i : ℕ}

theorem triangular_eliminate (R : ℕ → ℕ → ℂ)
    (hz : ∀ h j : ℕ, j < h → R h j = 0) (hd : ∀ h, R h h ≠ 0) (hi : i ≤ n) :
    ∃ c : ℕ → ℂ, (∀ h, h ∉ Ioc i n → c h = 0) ∧
      ∀ j ≤ n, R i j + ∑ h ∈ Ioc i n, c h * R h j = if j = i then R i i else 0 := by
  induction n,hi using Nat.le_induction with
  | base =>
    refine ⟨fun _ => 0,fun _ _ => rfl,?_⟩
    intro j hj
    rcases hj.eq_or_lt with e|h
    · subst j
      simp
    · simp [h.ne,hz i j h]
  | succ m him ih =>
    obtain ⟨c,hc,he⟩ := ih
    let v := -(R i (m+1) + ∑ h ∈ Ioc i m, c h * R h (m+1)) / R (m+1) (m+1)
    let f (h : ℕ) := if h = m+1 then v else c h
    have hs : Ioc i (m+1) = insert (m+1) (Ioc i m) := by
      ext h
      simp only [mem_Ioc,mem_insert]
      omega
    have hsum (j : ℕ) : (∑ h ∈ Ioc i (m+1), f h * R h j) =
        v * R (m+1) j + ∑ h ∈ Ioc i m, c h * R h j := by
      rw [hs,sum_insert (by simp),show f (m+1) = v from ite_eq_left rfl]
      congr 1
      apply sum_congr rfl
      intro h hh
      have hle := (mem_Ioc.mp hh).2
      rw [show f h = c h from ite_eq_right (by omega)]
    refine ⟨f,?_,?_⟩
    · intro h hh
      rw [hs,mem_insert,not_or] at hh
      exact (ite_eq_right hh.1).trans (hc h hh.2)
    · intro j hj
      rw [hsum]
      rcases hj.eq_or_lt with e|h
      · subst j
        rw [ite_eq_right (show m+1 ≠ i by omega)]
        unfold v
        rw [div_mul_cancel₀ _ (hd _)]
        ring
      · rw [hz _ _ h,mul_zero,zero_add,he j (Nat.le_of_lt_succ h)]

/-- Coefficients of (L X)^h (z X + L⁻¹ Y)^(n-h), indexed by the X degree. -/
def monomialRow (n : ℕ) (L : ℝ) (z : ℂ) (h j : ℕ) :=
  if h ≤ j then (L:ℂ)^h * ((n-h).choose (j-h) : ℂ) * z^(j-h) * (L:ℂ)⁻¹^(n-j)
  else 0

theorem monomial_diag (n : ℕ) (L : ℝ) (z : ℂ) (h : ℕ) :
    monomialRow n L z h h = (L:ℂ)^h * (L:ℂ)⁻¹^(n-h) := by
  simp [monomialRow]

theorem monomial_zero (n : ℕ) (L : ℝ) (z : ℂ) (h j : ℕ) (hlt : j < h) :
    monomialRow n L z h j = 0 := ite_eq_right (not_le.mpr hlt)

/-- The block sums of a tensor representative belong to the required coset
of row i modulo the rows of larger index. -/
def inCoset (R : ℕ → ℕ → ℂ) (i : ℕ) (Y : Tensor n) : Prop :=
  ∃ c : ℕ → ℂ, ∀ j : Fin (n+1), ∑ k, Y j k =
    R i j.val + ∑ h ∈ Ioc i n, c h * R h j.val

theorem spread_inCoset (R : ℕ → ℕ → ℂ)
    (hz : ∀ h j : ℕ, j < h → R h j = 0) (hd : ∀ h, R h h ≠ 0) (hi : i ≤ n) :
    inCoset R i (spread n i (R i i)) := by
  obtain ⟨c,_,he⟩ := triangular_eliminate R hz hd hi
  refine ⟨c,fun j => ?_⟩
  rw [he j.val (Nat.le_of_lt_succ j.isLt)]
  by_cases hj : j.val = i
  · rw [ite_eq_left hj]
    exact (spread_prescribed hi (R i i)).2 j hj
  · simp [spread,hj]

theorem coset_bound (R : ℕ → ℕ → ℂ) (hz : ∀ h j : ℕ, j < h → R h j = 0)
    (hi : i ≤ n) (Y : Tensor n) (hY : inCoset R i Y) :
    ‖R i i‖ / Real.sqrt (n.choose i) ≤ tensorLength Y := by
  obtain ⟨c,hc⟩ := hY
  let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  have he : (∑ k, Y j k) = R i i := by
    rw [hc j,sum_eq_zero,add_zero]
    · intro h hh
      rw [hz h j.val (mem_Ioc.mp hh).1,mul_zero]
  have hb := tensor_bound Y j
  rw [he] at hb
  exact hb

theorem coset_log_least (R : ℕ → ℕ → ℂ)
    (hz : ∀ h j : ℕ, j < h → R h j = 0) (hd : ∀ h, R h h ≠ 0) (hi : i ≤ n) :
    IsLeast {r : ℝ | ∃ Y : Tensor n, inCoset R i Y ∧ Real.log (tensorLength Y) = r}
      (Real.log (‖R i i‖ / Real.sqrt (n.choose i))) := by
  constructor
  · refine ⟨spread n i (R i i),spread_inCoset R hz hd hi,?_⟩
    rw [tensorLength,spread_energy hi,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  · rintro _ ⟨Y,hY,rfl⟩
    have hr := norm_pos_iff.mpr (hd i)
    have hp : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
    exact Real.log_le_log (by positivity) (coset_bound R hz hi Y hY)

def logDistance (n : ℕ) (L : ℝ) (z : ℂ) (i : ℕ) :=
  sInf {r : ℝ | ∃ Y : Tensor n,
    (∃ c : ℕ → ℂ, ∀ j : Fin (n+1), ∑ k, Y j k =
      monomialRow n L z i j.val + ∑ h ∈ Ioc i n, c h * monomialRow n L z h j.val) ∧
    Real.log (tensorLength Y) = r}

theorem logDistance_eq (hi : i ≤ n) {L : ℝ} (hL : 0 < L) (z : ℂ) :
    logDistance n L z i = gs n (Real.log L) i := by
  have hd (h : ℕ) : monomialRow n L z h h ≠ 0 := by
    have hp := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [monomial_diag]
    exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ (inv_ne_zero hp))
  have hm := (coset_log_least _ (monomial_zero n L z) hd hi).csInf_eq
  rw [monomial_diag,norm_mul,norm_pow,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hL.le,tensor_log_formula hi hL] at hm
  exact hm

end
end Global366.GainLink
#print axioms Global366.GainLink.triangular_eliminate
#print axioms Global366.GainLink.monomial_diag
#print axioms Global366.GainLink.monomial_zero
#print axioms Global366.GainLink.spread_inCoset
#print axioms Global366.GainLink.coset_bound
#print axioms Global366.GainLink.coset_log_least
#print axioms Global366.GainLink.logDistance_eq

namespace Global366.GainLink
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- The sheared row is exactly the symmetric-power polynomial coefficient,
with the same ordering as the finite-place matrix. -/
theorem monomial_coeff {n j : ℕ} (hj : j ≤ n) (L : ℝ) (z : ℂ) (h : ℕ) :
    coeff ((C (L:ℂ) * X)^h * (C z * X + C (L:ℂ)⁻¹)^(n-h)) j =
      monomialRow n L z h j := by
  have he := SymStep.coeff_entry n h j (L:ℂ) 0 z (L:ℂ)⁻¹
  rw [map_zero,add_zero] at he
  rw [he]
  rcases le_or_gt h j with hl|hl
  · rw [monomialRow,ite_eq_left hl,SymStep.entry,
      sum_eq_single_of_mem h (mem_range.mpr (Nat.lt_succ_self _))]
    · rw [sum_eq_single_of_mem (j-h) (mem_range.mpr (by omega))]
      · rw [ite_eq_left (show j = h + (j-h) by omega),show n-h-(j-h) = n-j by omega]
        simp only [Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one]
        ring
      · intro k _ hne
        exact ite_eq_right (show j ≠ h+k by omega)
    · intro m hm hne
      have hm' := mem_range.mp hm
      apply sum_eq_zero
      intro k _
      simp [zero_pow (show h-m ≠ 0 by omega)]
  · rw [SymStep.entry_triangular _ _ _ _ _ _ hl,monomial_zero n L z h j hl]

end Global366.GainLink
#print axioms Global366.GainLink.monomial_coeff
