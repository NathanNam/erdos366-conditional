import RealPoint
import RealSwap
import RealPerm

/-! Order independence for arbitrary lists in A. In S the order of
whole branch groups can be permuted. Within each group the definition
still reads the enumerated branches consecutively. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

theorem row_order {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (B : Rows F ι m) (hb : B.Independent) (L M : List ι)
    (h : ∀ i, L.count i = M.count i) : B.cost 0 L = B.cost 0 M :=
  count_eq B (swap B hb) L M h

open NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {σ : Fin e ≃ Fontaine.Branch p K}
variable (R : Constants K σ s Q) (X : Model F s Q d)

theorem orderA (L M : Schedule n) (h : ∀ i, L.count i = M.count i) :
    listA X L = listA X M := by
  apply congrArg extendQ
  funext r
  have hperm : L.Perm M := List.perm_iff_count.mpr h
  exact perm_cost _ (swap _ (model_independent X (valid F r) n)) hperm 0
    (by rw [Rows.ker_zero]; exact Module.Finite.fg_top)

theorem orderS (L M : Schedule n) (h : ∀ i, L.count i = M.count i)
    (hd : ∀ i, M.count i ≤ d) : listS R X L = listS R X M := by
  funext x
  rw [list_change R X L _ hd h,list_change R X M _ hd (fun _ => rfl),orderA X L M h]

theorem any_base (hd : 2 ≤ d) {u : ℝ} (hu : 1 ≤ u)
    (L : Schedule 1) (hl : ∀ i, L.count i = baseOrders p u i) :
    listA X L = baseA X u ∧ listS R X L = baseS R X u := by
  have h (i) := (hl i).trans (((basic_spec X hu (valid F 0)).1 i).symm)
  exact ⟨orderA X _ _ h,orderS R X _ _ h (fun i => (basic_depth X _ i).trans hd)⟩

theorem any_power (he : Even n) (hd : 3*n ≤ d) {u : ℝ} (hu : 1 ≤ u)
    (L : Schedule n) (hl : ∀ i, L.count i = profile p u n i) :
    listA X L = powerA X n u ∧ listS R X L = powerS R X n u := by
  have h (i) := (hl i).trans (((power_spec X n hu (valid F 0)).1 i).symm)
  exact ⟨orderA X _ _ h,orderS R X _ _ h (fun i => (power_depth X he _ i).trans hd)⟩

end
end Global366.RealLocal

#print axioms Global366.RealLocal.row_order
#print axioms Global366.RealLocal.orderA
#print axioms Global366.RealLocal.orderS
#print axioms Global366.RealLocal.any_base
#print axioms Global366.RealLocal.any_power
