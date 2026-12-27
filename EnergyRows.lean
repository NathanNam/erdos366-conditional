import GainPacket

/-! Changes of basis at every positive order in a slot. A row of the
change matrix expresses one new row in the old packet basis. Reindexing
only the columns makes the determinant square. -/
namespace Global366.SlotEnergy
open GainLink.Packet MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The new rows have their natural indices. A separate bijection
identifies the old column indices for taking the determinant. -/
structure RowBasis (K : Type) [Field K] {I J V : Type} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module K V] (old : I → V) (new : J → V) where
  reindex : J ≃ I
  change : Matrix J I K
  independent : LinearIndependent K old
  coordinates : ∀ j, new j = ∑ i, change j i • old i
  nonzero : (change.submatrix id reindex).det ≠ 0

namespace RowBasis
variable {K I J V : Type} [Field K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V] {old : I → V} {new : J → V}
  (D : RowBasis K old new)

def determinant := (D.change.submatrix id D.reindex).det

theorem determinant_ne : D.determinant ≠ 0 := D.nonzero

theorem determinant_empty [IsEmpty I] : D.determinant = 1 := by
  let : IsEmpty J := ⟨fun j => isEmptyElim (D.reindex j)⟩
  exact Matrix.det_isEmpty

include D in
theorem independent_new : LinearIndependent K new := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have ho (i : I) : (∑ j, c j * D.change j i) = 0 := by
    apply Fintype.linearIndependent_iff.mp D.independent (fun i => ∑ j, c j * D.change j i) _ i
    simp_rw [D.coordinates,smul_sum,smul_smul] at hc
    simp only [sum_smul]
    rw [sum_comm]
    exact hc
  apply Fintype.linearIndependent_iff.mp
    (Matrix.linearIndependent_rows_of_det_ne_zero D.nonzero) c
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.submatrix_apply,id_eq,
    Pi.zero_apply]
  exact ho (D.reindex j)

include D in
theorem span_eq : Submodule.span K (Set.range old) = Submodule.span K (Set.range new) := by
  symm
  let : FiniteDimensional K (Submodule.span K (Set.range old)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range old)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [D.coordinates]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · rw [finrank_span_eq_card D.independent,finrank_span_eq_card D.independent_new,
      Fintype.card_congr D.reindex]

end RowBasis

/-- The packet rows are fixed, while the final rows may vary with the
slot. At each positive frequency and each positive level, both families
are restricted to the rows which are still active at that level. -/
structure RowSystem (K : Type) [Field K] [NumberField K] (P S : Type)
    [Fintype P] [Fintype S] (n : ℕ)
    (q : P → Profile (Aut K)) (f : S → Profile (Aut K)) where
  packetRows : P → (Fin (n+1) ⊕ S → K)
  finalRows : Aut K → ℝ → (Fin (n+1) ⊕ S) → (Fin (n+1) ⊕ S → K)
  basis : ∀ (g : Aut K) (u : ℝ), 0 < u → ∀ b : ℕ, 0 < b →
    RowBasis K (fun j : {j // b ≤ q j g u} => packetRows j.val)
      (fun i : {i // b ≤ finalOrders f n g u i} => finalRows g u i.val)

namespace RowSystem

variable {K : Type} [Field K] [NumberField K] {P S : Type}
  [Fintype P] [Fintype S] {n : ℕ}
  {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  (r : RowSystem K P S n q f)

include r in
theorem balanced : Balanced q f n := by
  apply balanced_of_basis (K:=K) r.packetRows r.finalRows
  intro g
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  intro b hb
  let D := r.basis g u hu b hb
  exact ⟨D.independent,D.independent_new,D.span_eq⟩

/-- The values outside positive slots and levels are set to one. -/
def levelDet (g : Aut K) (u : ℝ) (b : ℕ) : K :=
  if hu : 0 < u then
    if hb : 0 < b then (r.basis g u hu b hb).determinant else 1
  else 1

theorem levelDet_ne (g : Aut K) (u : ℝ) (b : ℕ) : r.levelDet g u b ≠ 0 := by
  unfold levelDet
  split
  · split
    · exact RowBasis.determinant_ne _
    · exact one_ne_zero
  · exact one_ne_zero

theorem levelDet_tail (g : Aut K) (u : ℝ) {b : ℕ}
    (hb : univ.sup (fun j => q j g u) < b) : r.levelDet g u b = 1 := by
  let : IsEmpty {j // b ≤ q j g u} :=
    ⟨fun j => hb.not_ge (j.2.trans (le_sup (f:=fun j => q j g u) (mem_univ j.val)))⟩
  unfold levelDet
  split
  · split
    · exact RowBasis.determinant_empty _
    · rfl
  · rfl

def avgLog (a : K) : ℝ :=
  (∑ τ : K →ₐ[ℚ] ℂ, Real.log ‖τ a‖) / Module.finrank ℚ K

/-- Multiplicity determinant as a finite product, since levels above
the maximum packet order have no active rows. -/
def multDet (g : Aut K) (u : ℝ) : K :=
  ∏ k ∈ range (univ.sup (fun j => q j g u)), r.levelDet g u (k+1)

theorem multDet_ne (g : Aut K) (u : ℝ) : r.multDet g u ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => r.levelDet_ne _ _ _)

def slotLog (g : Aut K) (u : ℝ) : ℝ :=
  ∑ k ∈ range (univ.sup (fun j => q j g u)), avgLog (r.levelDet g u (k+1))

theorem slotLog_hasSum (g : Aut K) (u : ℝ) :
    HasSum (fun k : ℕ => avgLog (r.levelDet g u (k+1))) (r.slotLog g u) := by
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have hb : univ.sup (fun j => q j g u) < k+1 :=
    Nat.lt_succ_of_le (le_of_not_gt (mt mem_range.mpr hk))
  rw [r.levelDet_tail g u hb]
  simp [avgLog]

theorem slotLog_multDet (g : Aut K) (u : ℝ) :
    r.slotLog g u = avgLog (r.multDet g u) := by
  unfold slotLog avgLog multDet
  rw [← sum_div,sum_comm]
  apply congrArg (· / (Module.finrank ℚ K : ℝ))
  apply sum_congr rfl
  intro τ _
  rw [map_prod,norm_prod,Real.log_prod]
  intro k _
  exact norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (r.levelDet_ne _ _ _))

def IntegrableLogdet : Prop :=
  ∀ g, IntegrableOn (fun u => r.slotLog g u/u^2) (Set.Ioi (0:ℝ))

def logdet : ℝ :=
  ∑ g, ∫ u in Set.Ioi (0:ℝ), r.slotLog g u/u^2

theorem logdet_formula :
    r.logdet = ∑ g, ∫ u in Set.Ioi (0:ℝ), avgLog (r.multDet g u)/u^2 := by
  simp_rw [logdet,slotLog_multDet]

end RowSystem
end
end Global366.SlotEnergy

#print axioms Global366.SlotEnergy.RowBasis.determinant_ne
#print axioms Global366.SlotEnergy.RowBasis.determinant_empty
#print axioms Global366.SlotEnergy.RowBasis.independent_new
#print axioms Global366.SlotEnergy.RowBasis.span_eq
#print axioms Global366.SlotEnergy.RowSystem.balanced
#print axioms Global366.SlotEnergy.RowSystem.levelDet_ne
#print axioms Global366.SlotEnergy.RowSystem.levelDet_tail
#print axioms Global366.SlotEnergy.RowSystem.multDet_ne
#print axioms Global366.SlotEnergy.RowSystem.slotLog_hasSum
#print axioms Global366.SlotEnergy.RowSystem.slotLog_multDet
#print axioms Global366.SlotEnergy.RowSystem.logdet_formula
