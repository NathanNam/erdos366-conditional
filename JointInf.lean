import JointWitness
import ShiftScale
import Extend

/-! Construct real price functions for all six words from their actual
    simultaneous reading sets. No extra bounds on the differential
    of the integral coefficient s are required. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p]) {w a b : ℝ}

theorem joint_pivot_bounds (hs : VBound p.val s 0) :
    PivotBounds F (J1 F s) ∧ PivotBounds F (J2 F s) ∧
    PivotBounds F (J21 F s) ∧ PivotBounds F (J22 F s) ∧
    PivotBounds F (J12 F s) ∧ PivotBounds F (J121 F s) := by
  have dex : ∃ d, VBound p.val (F.D s) d := by
    by_cases hz : F.D s = 0
    · rw [hz]
      exact ⟨0,VBound.zero⟩
    obtain ⟨d,hd⟩ := VExact.exists (p:=p.val) hz
    exact ⟨d,hd.bound⟩
  obtain ⟨d,hd⟩ := dex
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro x _ U ht hu
    obtain ⟨_,_,_,_,_,_,h1,h2,h21,h22,h12,h121⟩ := joint_witness F s ht hu
    obtain ⟨b1,b2,b21,b22,b12,b121⟩ := joint_bddBelow F s hs hd ht hu
  · exact ⟨⟨_,h1⟩,b1⟩
  · exact ⟨⟨_,h2⟩,b2⟩
  · exact ⟨⟨_,h21⟩,b21⟩
  · exact ⟨⟨_,h22⟩,b22⟩
  · exact ⟨⟨_,h12⟩,b12⟩
  · exact ⟨⟨_,h121⟩,b121⟩

theorem joint_lip {J : F.A → ℝ → Prop} (hb : PivotBounds F J)
    (move : CanShift F J) : PivotLip F J := by
  intro x hx y hy U ht V ht' hu hv
  obtain ⟨ne,bd⟩ := hb x hx U ht hu
  obtain ⟨ne',bd'⟩ := hb y hy V ht' hv
  refine inf_close ne bd ne' bd' (fun _ ha => move ht ht' hu hv ha) ?_
  intro a ha
  rw [abs_sub_comm x y]
  exact move ht' ht hv hu ha

theorem pivots1 (hs : VBound p.val s 0) (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ L, RealPivots F (J1 F s) w a b L := by
  have hb := (joint_pivot_bounds F s hs).1
  exact extend_pivots F ha hab hw hb (joint_lip F hb (shift1 F s))

theorem pivots2 (hs : VBound p.val s 0) (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ L, RealPivots F (J2 F s) w a b L := by
  have hb := (joint_pivot_bounds F s hs).2.1
  exact extend_pivots F ha hab hw hb (joint_lip F hb (shift2 F s))

theorem pivots21 (hs : VBound p.val s 0) (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ L, RealPivots F (J21 F s) w a b L := by
  have hb := (joint_pivot_bounds F s hs).2.2.1
  exact extend_pivots F ha hab hw hb (joint_lip F hb (shift21 F s))

theorem pivots22 (hs : VBound p.val s 0) (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ L, RealPivots F (J22 F s) w a b L := by
  have hb := (joint_pivot_bounds F s hs).2.2.2.1
  exact extend_pivots F ha hab hw hb (joint_lip F hb (shift22 F s))

theorem pivots12 (hs : VBound p.val s 0) (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ L, RealPivots F (J12 F s) w a b L := by
  have hb := (joint_pivot_bounds F s hs).2.2.2.2.1
  exact extend_pivots F ha hab hw hb (joint_lip F hb (shift12 F s))

theorem pivots121 (hs : VBound p.val s 0) (ha : 0 < a) (hab : a < b) (hw : 0 ≤ w) :
    ∃ L, RealPivots F (J121 F s) w a b L := by
  have hb := (joint_pivot_bounds F s hs).2.2.2.2.2
  exact extend_pivots F ha hab hw hb (joint_lip F hb (shift121 F s))

end
end Global366
#print axioms Global366.joint_pivot_bounds
#print axioms Global366.joint_lip
#print axioms Global366.pivots1
#print axioms Global366.pivots2
#print axioms Global366.pivots21
#print axioms Global366.pivots22
#print axioms Global366.pivots12
#print axioms Global366.pivots121
