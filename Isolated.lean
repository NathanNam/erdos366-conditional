import Readings
import Integrals93

/-! Undo the common denominator and compare to the precise functions
integrated in the arithmetic profile. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93

/-- Working with U² and division by U implements opposite shifts.
This predicate makes sense on both coordinates of the dual number. -/
def Represents (U : F.A) (s : ℂ_[p]) (Y : F.A × F.A)
    (z : DualNumber ℂ_[p]) : Prop :=
  F.dual (F.frob j U) * z = value F j (U^2) s Y

theorem exists_rep {U : F.A} (hu : F.atShift j U ≠ 0) (s : ℂ_[p]) (Y : F.A × F.A) :
    ∃ z, Represents F j U s Y z := by
  have h : IsUnit (F.dual (F.frob j U)) := by
    rw [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
    exact hu
  obtain ⟨u,he⟩ := h
  refine ⟨↑u⁻¹ * value F j (U^2) s Y,?_⟩
  unfold Represents
  rw [← he, ← mul_assoc, Units.mul_inv, one_mul]

theorem restored {U : F.A} {X Y : F.A × F.A} {a b : DualNumber ℂ_[p]}
    (ha : Represents F j U s X a) (hb : Represents F j U s Y b) (hk : fst b = 0) :
    first F j (U^2) s X = F.atShift j U * fst a ∧
    first F j (U^2) s Y = 0 ∧
    second F j (U^2) s Y = F.atShift j U * (-snd b) := by
  unfold first second
  unfold Represents at ha hb
  simp only [← ha, ← hb, fst_mul, DualNumber.snd_mul, hk, F.fst_dual,
    Fontaine.atShift_apply, mul_zero, add_zero, mul_neg, and_self]

/-- Order one on any column, at any slot with realizable shift. -/
theorem one {w r : ℝ} {U : F.A} {X : F.A × F.A} {a : DualNumber ℂ_[p]}
    (hu : VExact p.val (F.atShift j U) (w/r/2)) (hs : VBound p.val s c)
    (ha : Represents F j U s X a) :
    VBound p.val (fst a) (layerOne c w r) := by
  have hR : VExact p.val (F.atShift j (U^2)) (w/r) := by
    rw [map_pow, sq]
    simpa only [add_halves] using hu.mul hu
  have h := primary F j hR.bound hs X
  unfold Represents at ha
  unfold first at h
  rw [← ha, fst_mul, F.fst_dual, ← Fontaine.atShift_apply] at h
  apply hu.cancel_left
  apply h.mono
  unfold layerOne
  exact le_min (by linarith [min_le_left (w/r/2) (c-w/r/2)])
    (by linarith [min_le_right (w/r/2) (c-w/r/2)])

/-- Order two on independently chosen columns. In particular an earlier
kernel at a different slot can further restrict either column. -/
theorem two {w r : ℝ} {U : F.A} {X Y : F.A × F.A} {a b : DualNumber ℂ_[p]}
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift j U) (w/r/2))
    (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    (ha : Represents F j U s X a) (hb : Represents F j U s Y b) (hk : fst b = 0) :
    VBound p.val (fst a * (-snd b)) (layerTwo c d w r) := by
  have hR : VExact p.val (F.atShift j (U^2)) (w/r) := by
    rw [map_pow, sq]
    simpa only [add_halves] using hu.mul hu
  obtain ⟨ha',hk',hb'⟩ := restored F j ha hb hk
  have h := product F j (F.T.pow_mem ht 2) hR hc hs hd X Y hk'
  rw [ha', hb', mul_mul_mul_comm] at h
  apply (hu.mul hu).cancel_left
  apply h.mono
  unfold layerTwo
  have h₁ := min_le_left (w/r) (min d (2*c-w/r))
  have h₂ := (min_le_right (w/r) (min d (2*c-w/r))).trans (min_le_left ..)
  have h₃ := (min_le_right (w/r) (min d (2*c-w/r))).trans (min_le_right ..)
  refine le_min ?_ (by linarith)
  rcases min_choice (w/r) c with e|e <;> rw [e] <;> linarith

end
end Read366
#print axioms Read366.exists_rep
#print axioms Read366.restored
#print axioms Read366.one
#print axioms Read366.two
