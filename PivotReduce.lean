import PivotFull

/-! Integral triangularization over a nonarchimedean field. At each row
we swap a maximal remaining entry into place and clear later columns.
Both operations are invertible on the product of closed unit balls. -/
namespace Global366.SymStep
open Matrix Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Reduction
variable {K : Type} [NormedField K] [IsUltrametricDist K] {m : ℕ}

abbrev Mat (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K

structure Safe (U V : Mat m K) : Prop where
  uv : U * V = 1
  vu : V * U = 1
  small : ∀ i j, ‖U i j‖ ≤ 1
  inv_small : ∀ i j, ‖V i j‖ ≤ 1
  volume : ‖U.det‖ = 1

omit [IsUltrametricDist K] in
private theorem small_one (i j : Fin m) : ‖(1 : Mat m K) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split <;> simp

private theorem small_mul {U W : Mat m K} (hu : ∀ i j, ‖U i j‖ ≤ 1)
    (hw : ∀ i j, ‖W i j‖ ≤ 1) (i j : Fin m) : ‖(U * W) i j‖ ≤ 1 := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro k _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hu _ _) (norm_nonneg _)).trans (by rw [one_mul]; exact hw _ _)

theorem Safe.comp {U V W Z : Mat m K} (h : Safe U V) (k : Safe W Z) :
    Safe (U * W) (Z * V) where
  uv := by rw [mul_assoc,← mul_assoc W,k.uv,one_mul,h.uv]
  vu := by rw [mul_assoc,← mul_assoc V,h.vu,one_mul,k.vu]
  small := small_mul h.small k.small
  inv_small := small_mul k.inv_small h.inv_small
  volume := by rw [Matrix.det_mul,norm_mul,h.volume,k.volume,mul_one]

variable (K) in
def swap (k l : Fin m) : Mat m K :=
  Matrix.of fun i j => if i = Equiv.swap k l j then 1 else 0

omit [IsUltrametricDist K] in
theorem apply_swap (U : Mat m K) (k l i j : Fin m) :
    (U * swap K k l) i j = U i (Equiv.swap k l j) := by
  simp [Matrix.mul_apply,swap,mul_ite]

omit [IsUltrametricDist K] in
theorem safe_swap (k l : Fin m) : Safe (swap K k l) (swap K k l) := by
  have h : swap K k l * swap K k l = 1 := by
    ext i j
    rw [apply_swap]
    simp [swap,Matrix.one_apply]
  have hs (i j : Fin m) : ‖swap K k l i j‖ ≤ 1 := by
    simp only [swap,Matrix.of_apply]
    split <;> simp
  refine ⟨h,h,hs,hs,?_⟩
  have e := congrArg (fun M : Mat m K => ‖M.det‖) h
  simp only [Matrix.det_mul,norm_mul,Matrix.det_one,norm_one] at e
  nlinarith [norm_nonneg (swap K k l).det]

def adjust (k : Fin m) (a : Fin m → K) : Mat m K :=
  Matrix.of fun i j => if i = k then a j else 0

omit [IsUltrametricDist K] in
theorem apply_adjust (U : Mat m K) (k : Fin m) (a : Fin m → K) (i j : Fin m) :
    (U * adjust k a) i j = U i k * a j := by
  simp [Matrix.mul_apply,adjust,mul_ite]

theorem safe_adjust (k : Fin m) (a : Fin m → K)
    (ha : ∀ j, j ≤ k → a j = 0) (hb : ∀ j, ‖a j‖ ≤ 1) :
    Safe (1 - adjust k a) (1 + adjust k a) := by
  have hz : adjust k a * adjust k a = 0 := by
    ext i j
    rw [apply_adjust]
    simp [adjust,ha k le_rfl]
  have hs (i j : Fin m) : ‖adjust k a i j‖ ≤ 1 := by
    simp only [adjust,Matrix.of_apply]
    split
    · exact hb _
    · simp
  have ht : (1 - adjust k a).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    by_cases h : i = k
    · subst i
      simp [hij.ne',adjust,ha j hij.le]
    · simp [hij.ne',adjust,h]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mul_add,mul_one,sub_mul,hz,one_mul]
    abel
  · rw [mul_sub,mul_one,add_mul,hz,one_mul]
    abel
  · intro i j
    rw [Matrix.sub_apply,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (small_one _ _) (by rw [norm_neg]; exact hs _ _))
  · intro i j
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (small_one _ _) (hs _ _))
  · rw [Matrix.det_of_isUpperTriangular ht]
    have he (i : Fin m) : (1 - adjust k a) i i = 1 := by
      by_cases h : i = k
      · subst i
        simp [adjust,ha k le_rfl]
      · simp [adjust,h]
    simp [he]


def Cleared (g : Mat m K) (r : ℕ) := ∀ i j : Fin m, i.val < r → i < j → g i j = 0

theorem advance (g : Mat m K) (k : Fin m) (hg : Cleared g k.val) :
    ∃ U V : Mat m K, Safe U V ∧ Cleared (g * U) (k.val+1) := by
  let s := univ.filter (fun j : Fin m => k ≤ j)
  have hmem (j : Fin m) : j ∈ s ↔ k ≤ j := by simp [s]
  obtain ⟨l,hl,hm⟩ := exists_max_image s (fun j => ‖g k j‖) ⟨k,(hmem k).mpr le_rfl⟩
  have hkl := (hmem l).mp hl
  let W := swap K k l
  let b := g * W
  have bk : b k k = g k l := by simp [b,W,apply_swap]
  have hb (i j : Fin m) (hi : i < k) (hij : i < j) : b i j = 0 := by
    rw [show b i j = g i (Equiv.swap k l j) from apply_swap g k l i j]
    apply hg _ _ hi
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hmax (j : Fin m) (hj : k < j) : ‖b k j‖ ≤ ‖b k k‖ := by
    rw [bk,show b k j = g k (Equiv.swap k l j) from apply_swap g k l k j]
    apply hm
    rw [hmem,Equiv.swap_apply_def]
    split_ifs <;> omega
  let a (j : Fin m) := if k < j then b k j / b k k else 0
  have ha (j : Fin m) (hj : j ≤ k) : a j = 0 := by simp [a,not_lt.mpr hj]
  have ha' (j : Fin m) : ‖a j‖ ≤ 1 := by
    by_cases hj : k < j
    · rw [show a j = b k j / b k k by simp [a,hj],norm_div]
      by_cases hz : b k k = 0
      · simp [hz]
      · exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr (by rw [one_mul]; exact hmax j hj)
    · simp [a,hj]
  refine ⟨W * (1 - adjust k a),(1 + adjust k a) * W,
    (safe_swap k l).comp (safe_adjust k a ha ha'),?_⟩
  intro i j hi hij
  rw [← mul_assoc,mul_sub,mul_one,Matrix.sub_apply,apply_adjust]
  change b i j - b i k * a j = 0
  rcases lt_or_eq_of_le (show i ≤ k by omega) with hi' | rfl
  · simp [hb i j hi' hij,hb i k hi' hi']
  · rw [show a j = b i j / b i i by simp [a,hij]]
    by_cases hz : b i i = 0
    · have hj := hmax j hij
      rw [hz,norm_zero] at hj
      have he := norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
      simp [he]
    · rw [mul_div_cancel₀ _ hz,sub_self]

theorem all_rows (g : Mat m K) (r : ℕ) (hr : r ≤ m) :
    ∃ U V : Mat m K, Safe U V ∧ Cleared (g * U) r := by
  induction r with
  | zero =>
    exact ⟨1,1,⟨one_mul _,one_mul _,small_one,small_one,by simp⟩,fun _ _ h => by omega⟩
  | succ r ih =>
    obtain ⟨U,V,h,hg⟩ := ih (by omega)
    obtain ⟨W,Z,k,hb⟩ := advance (g * U) ⟨r,hr⟩ hg
    exact ⟨U * W,Z * V,h.comp k,by rw [← mul_assoc]; exact hb⟩

end Reduction
open Reduction

theorem reduce_full {p : Nat.Primes} {m : ℕ} (g : Matrix (Fin m) (Fin m) ℂ_[p])
    (_hg : g.det ≠ 0) :
    ∃ U V : Matrix (Fin m) (Fin m) ℂ_[p], U * V = 1 ∧ V * U = 1 ∧
      (∀ i j, ‖U i j‖ ≤ 1) ∧ (∀ i j, ‖V i j‖ ≤ 1) ∧ ‖U.det‖ = 1 ∧
      (g * U).IsLowerTriangular := by
  obtain ⟨U,V,h,hg⟩ := all_rows g m le_rfl
  exact ⟨U,V,h.uv,h.vu,h.small,h.inv_small,h.volume,fun {i j} hij => hg i j i.isLt hij⟩

variable {p : Nat.Primes} {m : ℕ} {g U : Matrix (Fin m) (Fin m) ℂ_[p]} {b : ℝ}

theorem reduced_sum (hg : VExact p.val g.det b) (hu : ‖U.det‖ = 1)
    (ht : (g * U).IsLowerTriangular) (v : Fin m → ℝ)
    (hv : ∀ i, VExact p.val ((g * U) i i) (v i)) : (∑ i, v i) = b := by
  have hdu : VExact p.val U.det 0 := by rw [VExact,neg_zero,Real.rpow_zero,hu]
  have hd : VExact p.val (∏ i, (g * U) i i) b := by
    rw [← Matrix.det_of_isLowerTriangular _ ht,Matrix.det_mul]
    simpa only [add_zero] using hg.mul hdu
  have hprod (s : Finset (Fin m)) :
      VExact p.val (∏ i ∈ s, (g * U) i i) (∑ i ∈ s, v i) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty,sum_empty]; exact VExact.one
    | @insert a s ha ih =>
      rw [prod_insert ha,sum_insert ha]
      exact (hv a).mul ih
  exact (hprod univ).unique hd

/-- The diagonal valuations are finite and sum to the prescribed
determinant valuation. The assertion about attainable pivots is separate. -/
theorem reduce_with_sum (hg : VExact p.val g.det b) :
    ∃ (U V : Matrix (Fin m) (Fin m) ℂ_[p]) (v : Fin m → ℝ),
      U * V = 1 ∧ V * U = 1 ∧
      (∀ i j, ‖U i j‖ ≤ 1) ∧ (∀ i j, ‖V i j‖ ≤ 1) ∧ ‖U.det‖ = 1 ∧
      (g * U).IsLowerTriangular ∧
      (∀ i, VExact p.val ((g * U) i i) (v i)) ∧ (∑ i, v i) = b := by
  obtain ⟨U,V,huv,hvu,hu,hv,hd,ht⟩ := reduce_full g hg.ne
  have hn : U.det ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
  have hprod : (∏ i, (g * U) i i) ≠ 0 := by
    rw [← Matrix.det_of_isLowerTriangular _ ht,Matrix.det_mul]
    exact mul_ne_zero hg.ne hn
  have hnz (i : Fin m) : (g * U) i i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hprod i (mem_univ i)
  choose v he using (fun i => VExact.exists (p := p.val) (hnz i))
  exact ⟨U,V,v,huv,hvu,hu,hv,hd,ht,he,reduced_sum hg hd ht v he⟩

end
end Global366.SymStep
#print axioms Global366.SymStep.Reduction.advance
#print axioms Global366.SymStep.Reduction.all_rows
#print axioms Global366.SymStep.reduce_full
#print axioms Global366.SymStep.reduced_sum
#print axioms Global366.SymStep.reduce_with_sum
