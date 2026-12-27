import Cells
import WordsWitness

/-! At weight zero one may instead start at the doubled slot, before
reading the earlier slot, using the actual unshifted kernel predicates.
The cell infimum is independent of any minimum-attainment theorem. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable (F : Fontaine p) (s : ℂ_[p])

def backSet : Set ℝ :=
  if p.val=2 then
    {r | ∃ a b t, A22 F s a ∧ A21 F s b ∧ A121 F s t ∧ r=4/15*a + b/30 + t/5}
  else
    {r | ∃ a b t, A2 F s a ∧ A21 F s b ∧ A12 F s t ∧ r=4/15*a + b/5 + t/5}

theorem backNonempty : (backSet F s).Nonempty := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he⟩ := words_witness F s
  unfold backSet
  split
  · exact ⟨_,d,b,e,hd,hb,he,rfl⟩
  · exact ⟨_,a,b,c,ha,hb,hc,rfl⟩

theorem someLoss : ∃ d, Loss F s d := by
  by_cases h : F.D s = 0
  · refine ⟨0,le_rfl,?_,Or.inl rfl⟩
    rw [h]
    exact VBound.zero
  obtain ⟨d,hd⟩ := VExact.exists (p:=p.val) h
  obtain ⟨u,_,hu⟩ := loss_exists F (le_max_left 0 (-d))
    (hd.bound.mono (show -max 0 (-d) ≤ d by linarith [le_max_right 0 (-d)]))
  exact ⟨u,hu⟩

theorem backBound (hs : VBound p.val s 0) : BddBelow (backSet F s) := by
  have hu := small hs le_rfl
  obtain ⟨d,hd⟩ := someLoss F s
  have nonneg (j : ℕ) {H : Col F → Prop} {z} (h : Single F j s H z) : 0 ≤ z := by
    obtain ⟨X,_,hh⟩ := h
    exact hh.bound_iff.mp (integralFirst F j hu X)
  have h21 {b} (h : A21 F s b) : -d ≤ b := by
    obtain ⟨u,v,ha,hb,rfl⟩ := h
    exact le_add_of_le_of_nonneg (start F 0 hu hd ha)
      (div_nonneg (nonneg 1 hb) (by positivity))
  refine ⟨-2*d,?_⟩
  rintro z hz
  have hpos := hd.1
  unfold backSet at hz
  split at hz
  · next hp =>
      obtain ⟨a,b,t,⟨u,v,h1,h2,rfl⟩,h3,⟨i,j,k,h4,h5,h6,rfl⟩,rfl⟩ := hz
      rw [hp]
      push_cast
      linarith only [hpos,start F 0 hu hd h1,start F 1 hu hd h2,
        h21 h3, start F 1 hu hd h4, nonneg 0 h5,nonneg 2 h6]
  · obtain ⟨a,b,t,h1,h2,⟨u,v,h3,h4,rfl⟩,rfl⟩ := hz
    have pos : 0<(p.val:ℝ) := by linarith [pgt p]
    have hv : -d ≤ u/p.val := (le_div_iff₀ pos).mpr (by nlinarith [pgt p,start F 1 hu hd h3])
    linarith only [hpos,start F 0 hu hd h1,h21 h2,hv,nonneg 0 h4]

def back := sInf (backSet F s)

theorem back_spec (hs : VBound p.val s 0) : IsGLB (backSet F s) (back F s) :=
  isGLB_csInf (backNonempty F s) (backBound F s hs)

theorem back_two (hp : p.val=2) {b : ℝ}
    (h : ∀ u v t, A22 F s u → A21 F s v → A121 F s t → b ≤ binarySum u v t) :
    mass/2*b ≤ back F s := by
  apply le_csInf (backNonempty F s)
  intro r hr
  rw [backSet,ite_eq_left hp] at hr
  obtain ⟨u,v,t,h1,h2,h3,rfl⟩ := hr
  unfold mass
  specialize h u v t h1 h2 h3
  unfold binarySum at h
  linarith

theorem back_three (hp : p.val=3) {b : ℝ}
    (h : ∀ u v t, A2 F s u → A21 F s v → A12 F s t → b ≤ ternarySum u v t) :
    mass/2*b ≤ back F s := by
  apply le_csInf (backNonempty F s)
  intro r hr
  rw [backSet,ite_eq_right (by omega : p.val≠2)] at hr
  obtain ⟨u,v,t,h1,h2,h3,rfl⟩ := hr
  unfold mass
  specialize h u v t h1 h2 h3
  unfold ternarySum at h
  linarith

end
end Global366
#print axioms Global366.back_spec
#print axioms Global366.back_two
#print axioms Global366.back_three
