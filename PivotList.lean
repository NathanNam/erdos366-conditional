import PivotReduce
import PivotStep

/-! The full-list determinant rule for a matrix of simultaneous readings.
We minimize over the unit ball subject to all earlier readings vanishing.
No independence of the reading order is assumed. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {m : ℕ}
local notation "K" => ℂ_[p]
local notation "Mat" => Matrix (Fin m) (Fin m) K

def listValues (g : Mat) (i : Fin m) : Set ℝ :=
  {x | ∃ u : Fin m → K, (∀ l, ‖u l‖ ≤ 1) ∧ (∀ l, l < i → (g *ᵥ u) l = 0) ∧
    (g *ᵥ u) i ≠ 0 ∧ ord p ((g *ᵥ u) i) = x}
def listCost (g : Mat) := ∑ i, sInf (listValues g i)

theorem within {U : Mat} {u : Fin m → K}
    (hU : ∀ i j, ‖U i j‖ ≤ 1) (hu : ∀ j, ‖u j‖ ≤ 1) (i : Fin m) :
    ‖(U *ᵥ u) i‖ ≤ 1 := by
  rw [mulVec,dotProduct]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro j _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hU i j) (norm_nonneg _)).trans (by rw [one_mul]; exact hu _)

theorem list_change {g U V : Mat}
    (huv : U * V = 1) (hU : ∀ i j, ‖U i j‖ ≤ 1) (hV : ∀ i j, ‖V i j‖ ≤ 1) (i : Fin m) :
    listValues (g*U) i = listValues g i := by
  ext x
  constructor
  · rintro ⟨u,hu,h0,hn,rfl⟩
    simp only [← Matrix.mulVec_mulVec] at h0 hn ⊢
    exact ⟨_,within hU hu,h0,hn,rfl⟩
  · rintro ⟨u,hu,h0,hn,rfl⟩
    have he : (g*U) *ᵥ (V *ᵥ u) = g *ᵥ u := by
      rw [Matrix.mulVec_mulVec,mul_assoc,huv,mul_one]
    exact ⟨_,within hV hu,by rwa [he],by rwa [he],by rw [he]⟩

theorem diag_value {g : Mat} (htri : g.IsLowerTriangular) (i : Fin m) (u : Fin m → K)
    (h : ∀ l, l < i → u l = 0) : (g *ᵥ u) i = g i i * u i := by
  rw [mulVec,dotProduct,Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt|hgt
    · rw [h j hlt,mul_zero]
    · rw [htri hgt,zero_mul]
  · exact fun hmem => (hmem (mem_univ i)).elim

theorem diagonal_ne {g : Mat} (htri : g.IsLowerTriangular) (hg : g.det ≠ 0)
    (i : Fin m) : g i i ≠ 0 := by
  intro h
  apply hg
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_eq_zero (mem_univ i) h

theorem zeros_before {g : Mat} (htri : g.IsLowerTriangular) (hg : g.det ≠ 0)
    (i : Fin m) (u : Fin m → K) (h : ∀ l, l < i → (g *ᵥ u) l = 0) :
    ∀ j, j < i → u j = 0 := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    have h0 := h j hj
    rw [diag_value htri j u (fun l hl => ih l hl (hl.trans hj))] at h0
    exact (mul_eq_zero.mp h0).resolve_left (diagonal_ne htri hg j)

theorem diag_min {g : Mat} (htri : g.IsLowerTriangular) (hg : g.det ≠ 0) (i : Fin m) :
    IsLeast (listValues g i) (ord p (g i i)) := by
  have hn := diagonal_ne htri hg i
  constructor
  · let u : Fin m → K := fun j => if j=i then 1 else 0
    have hv (l : Fin m) : (g *ᵥ u) l = g l i := by
      simp [mulVec,dotProduct,u]
    refine ⟨u,?_,fun l hl => (hv l).trans (htri hl),by rwa [hv],by rw [hv]⟩
    intro l
    simp only [u]
    split <;> simp
  · rintro _ ⟨u,hu,h,hne,rfl⟩
    apply (VExact.of_log (p:=p.val) hne).bound_iff.mp
    apply (VExact.of_log (p:=p.val) hn).bound.of_norm_le
    rw [diag_value htri i u (zeros_before htri hg i u h),norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu i)

end
end Global366.SymStep
#print axioms Global366.SymStep.list_change
#print axioms Global366.SymStep.diag_min
