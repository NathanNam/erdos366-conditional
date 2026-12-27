import RealScale
import RealPrimitive
import RealLog

/-! The primitive rank-two sum is obtained by dividing the original
nonzero readings by a coordinate of maximal norm, before taking infima. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

variable (X : Model F s Q d)

def primitiveList (L : Schedule 1) : ℝ → ℝ :=
  extendQ (fun r => scaledCost (modelRows X (valid F r) 1)
    (fun i => coordinate X i.1) 0 L)

def adjust (L : Schedule 1) :=
  ∑ i : Fin 8 × Fin (1+1), 1/(p.val:ℝ)^i.1.val * (L.count i:ℝ) * ord p (coordinate X i.1)

theorem adjust_eq (L : Schedule 1) (hU : RationalShift F q U) :
    (modelRows X hU 1).cost 0 L =
      scaledCost (modelRows X hU 1) (fun i => coordinate X i.1) 0 L + adjust X L := by
  rw [scaled_eq _ (model_independent X hU 1) _ (fun i => coordinate_ne X i.1)]
  congr 1
  apply sum_congr rfl
  intro i _
  have h : @List.count _ (instBEqOfDecidableEq) i L = L.count i := by
    induction L with
    | nil => rfl
    | cons j L ih => simp only [List.count_cons,beq_iff_eq,ih]
  rw [h]
  rfl

theorem primitive_eq (L : Schedule 1) :
    primitiveList X L = fun x => listA X L x - adjust X L := by
  apply extendQ_eq ((listA_lip X L).continuous.sub continuous_const)
  intro r
  simp only [Pi.sub_apply]
  rw [listA_cast,adjust_eq X L (valid F r),add_sub_cancel_right]

theorem primitive_spec (L : Schedule 1) (hq : 0 ≤ q) (hU : RationalShift F q U) :
    primitiveList X L q = scaledCost (modelRows X hU 1) (fun i => coordinate X i.1) 0 L := by
  simp only [primitive_eq]
  rw [listA_spec X L hq hU,adjust_eq X L hU,add_sub_cancel_right]

def rowTerm (u : ℝ) :=
  ∑ i : Fin 8, 1/(p.val:ℝ)^i.val * (levels p u i:ℝ) * ord p (coordinate X i)

theorem adjust_basic {u : ℝ} (hu : 1 ≤ u) :
    adjust X (basic X (pattern p u)) = rowTerm X u := by
  have h := (basic_spec X hu (valid F 0)).1
  rw [adjust,Fintype.sum_prod_type,rowTerm]
  apply sum_congr rfl
  intro i _
  simp [Fin.sum_univ_two,h,baseOrders,target]

end
end Global366.RealLocal

#print axioms Global366.RealLocal.primitive_spec
#print axioms Global366.RealLocal.adjust_basic
