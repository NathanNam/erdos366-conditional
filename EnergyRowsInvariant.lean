import EnergyRows

/-! Reindexing the active packet columns changes at most the sign.
Consequently the averaged logarithm and its integral are independent
of every auxiliary bijection and coefficient witness. -/
namespace Global366.SlotEnergy
open GainLink.Packet MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RowBasis
variable {K I J V : Type} [Field K] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module K V] {old : I → V} {new : J → V}
  (D E : RowBasis K old new)

theorem change_unique : D.change = E.change := by
  ext j i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp D.independent
    (fun t => D.change j t - E.change j t) _ i
  simp_rw [sub_smul,sum_sub_distrib,← D.coordinates j,← E.coordinates j,sub_self]

theorem determinant_sign :
    D.determinant = E.determinant ∨ D.determinant = -E.determinant := by
  let σ : Equiv.Perm J := D.reindex.trans E.reindex.symm
  have he : D.change.submatrix id D.reindex =
      (E.change.submatrix id E.reindex).submatrix id σ := by
    rw [D.change_unique E]
    ext j k
    simp [σ]
  unfold determinant
  rw [he,Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

theorem determinant_norm [Algebra ℚ K] {old' : I → V} {new' : J → V} (D' : RowBasis K old' new')
    (τ : K →ₐ[ℚ] ℂ) (ho : old = old') (hn : new = new') :
    ‖τ D.determinant‖ = ‖τ D'.determinant‖ := by
  cases ho
  cases hn
  rcases D.determinant_sign D' with h|h
  · rw [h]
  · rw [h,map_neg,norm_neg]

end RowBasis

namespace RowSystem
variable {K : Type} [Field K] [NumberField K] {P S : Type} [Fintype P] [Fintype S] {n : ℕ}
  {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  (r t : RowSystem K P S n q f)

theorem slotLog_congr {g : Aut K} {u : ℝ} (hu : 0 < u)
    (hp : ∀ j, 0 < q j g u → r.packetRows j = t.packetRows j)
    (hf : ∀ i, 0 < finalOrders f n g u i → r.finalRows g u i = t.finalRows g u i) :
    r.slotLog g u = t.slotLog g u := by
  unfold slotLog
  apply sum_congr rfl
  intro k _
  have hk := Nat.succ_pos k
  simp only [avgLog,levelDet,dite_eq_left hu,dite_eq_left hk]
  apply congrArg (· / (Module.finrank ℚ K : ℝ))
  apply sum_congr rfl
  intro τ _
  apply congrArg Real.log
  exact RowBasis.determinant_norm (r.basis g u hu (k+1) hk) (t.basis g u hu (k+1) hk) τ
    (funext fun j => hp j.val (hk.trans_le j.2))
    (funext fun i => hf i.val (hk.trans_le i.2))

theorem logdet_congr
    (he : ∀ g, ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)),
      (∀ j, 0 < q j g u → r.packetRows j = t.packetRows j) ∧
      (∀ i, 0 < finalOrders f n g u i → r.finalRows g u i = t.finalRows g u i)) :
    r.logdet = t.logdet := by
  unfold logdet
  apply sum_congr rfl
  intro g _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,he g] with u hu h
  exact congrArg (· / u^2) (r.slotLog_congr t hu h.1 h.2)

end RowSystem
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.RowBasis.change_unique
#print axioms Global366.SlotEnergy.RowBasis.determinant_sign
#print axioms Global366.SlotEnergy.RowBasis.determinant_norm
#print axioms Global366.SlotEnergy.RowSystem.slotLog_congr
#print axioms Global366.SlotEnergy.RowSystem.logdet_congr
