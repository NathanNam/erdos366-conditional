import EnergyDiagonal
import EnergyExampleGrid
import EnergyOperator

/-! An explicit diagonal presentation on the common refinement.
At a matching automorphism, exactly the first q of the equal-share
leaves are marked. This proves existence without any error budget. -/
namespace Global366.SlotEnergy
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {K : Type} [Field K] [NumberField K] {x y : K}

namespace Diagonal

abbrev Leaves (n : ℕ) := Fin (2^(3*n+1))

def markers (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Marks K (Tags K n) (Leaves n) :=
  fun a l g u => a.1 = g ∧ l.val <
    Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat a.2.val

theorem markers_step (n : ℕ) (a : Tags K n) (l : Leaves n) :
    actualMesh.Step (indicator (markers K n) a l) := by
  have hs := orders_step (K:=K) n a.2
  refine ⟨actualMesh.positive,actualMesh.increasing,?_,?_⟩
  · intro g m hm t ht
    have he := hs.on_cell g m hm t ht
    have hw : markers K n a l g t ↔ markers K n a l g (actualMesh.z m) := by
      unfold markers
      rw [he]
    unfold indicator
    by_cases hz : markers K n a l g t
    · rw [ite_eq_left hz,ite_eq_left (hw.mp hz)]
    · rw [ite_eq_right hz,ite_eq_right (mt hw.mpr hz)]
  · intro g t hp ht
    have he := hs.off_grid g t hp ht
    apply ite_eq_right
    intro hz
    have hlt := hz.2
    rw [he] at hlt
    exact (Nat.not_lt_zero _) hlt

theorem marked_count {m k : ℕ} (hk : k ≤ m) :
    (∑ i : Fin m, if i.val < k then 1 else (0:ℕ)) = k := by
  have he : (range m).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else (0:ℕ)) m,
    ← sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

theorem markers_slots (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Slots (counts (markers K n)) := by
  intro a g u hu
  by_cases h : a.1 = g
  · have ht := orders_bound n a.2 u hu
    have hm : 3*n ≤ 2^(3*n+1) := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
    simp only [counts,indicator,markers,h,true_and,ite_true]
    exact marked_count (ht.trans hm)
  · simp [counts,indicator,markers,h]

theorem leaves_two (n : ℕ) : 2 ≤ Fintype.card (Leaves n) := by
  rw [Fintype.card_fin]
  simpa using pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (show 1 ≤ 3*n+1 by omega)

theorem equal_shares (n : ℕ) :
    (∑ _ : Leaves n, ((2:ℝ)^(3*n+1))⁻¹) = 1 := by
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_inv_cancel₀ (by positivity)]

omit [NumberField K] in
theorem complete (h : Nonrational x y) : x*0-y*(-y⁻¹) = 1 := by
  rw [mul_zero,mul_neg,mul_inv_cancel₀ h.1,zero_sub,neg_neg]

def presentation (h : Nonrational x y) (n : ℕ) :
    Presentation x y (Tags K n) Empty (Leaves n) n where
  mesh := actualMesh
  someRows := Fintype.card_pos
  twoLeaves := leaves_two n
  depth _ := 3*n+1
  positive _ := Nat.succ_pos _
  kraft := equal_shares n
  marked := markers K n
  scalar := Scalar K
  leafStep := markers_step n
  scalarStep s := isEmptyElim s
  rows := system (complete h) (markers_slots K n)
  form := form (complete h) (markers_slots K n)
  logInt := by
    intro g
    simp [system_slotLog]
  Λ := operatorConst (system (complete h) (markers_slots K n))
  bound := operator_bound _

end Diagonal

theorem diagonal_presentation (h : Nonrational x y) (n : ℕ) :
    ∃ d : Presentation x y (Aut K × Fin (n+1)) Empty (Fin (2^(3*n+1))) n,
      d.rows.logdet = 0 ∧ ∀ g u v, 0 < u → 0 < v → d.rows.finalRows g u = d.rows.finalRows g v := by
  refine ⟨Diagonal.presentation h n,?_,fun _ _ _ _ _ => rfl⟩
  change (Diagonal.system (Diagonal.complete h) (Diagonal.markers_slots K n)).logdet = 0
  simp [RowSystem.logdet,Diagonal.system_slotLog]

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Diagonal.markers_step
#print axioms Global366.SlotEnergy.Diagonal.marked_count
#print axioms Global366.SlotEnergy.Diagonal.markers_slots
#print axioms Global366.SlotEnergy.Diagonal.leaves_two
#print axioms Global366.SlotEnergy.Diagonal.equal_shares
#print axioms Global366.SlotEnergy.Diagonal.complete
#check Global366.SlotEnergy.diagonal_presentation
#print axioms Global366.SlotEnergy.diagonal_presentation
