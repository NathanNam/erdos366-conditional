import EnergyArchConj

/-! Reciprocal interval kernels on a nonuniform positive frequency grid.
The grid has endpoints z 0, ..., z N. Piece m has reciprocal interval
[1/z(m+1),1/z m]. In the same-label sum l > m places the l-interval
on the left. In the conjugate sum the two directions each carry 1/4. -/
namespace Global366.SlotEnergy
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def cellLeft (z : ℕ → ℝ) (m : ℕ) := 1 / z (m+1)
def cellRight (z : ℕ → ℝ) (m : ℕ) := 1 / z m

def gridDiag (z c : ℕ → ℝ) (m : ℕ) :=
  diagonalSource (cellLeft z m) (cellRight z m) (c m)

def gridCross (z c : ℕ → ℝ) (l m : ℕ) :=
  crossSource (cellLeft z l) (cellRight z l) (c l)
    (cellLeft z m) (cellRight z m) (c m)

def gridReflect (z c d : ℕ → ℝ) (l m : ℕ) :=
  reflectionSource (cellLeft z l) (cellRight z l) (c l)
    (cellLeft z m) (cellRight z m) (d m)

/-- Contribution from one label with samples c and its conjugate with samples d.
The last sum is over the entire square including equal cell indices. -/
def labelGrid (N : ℕ) (z c d : ℕ → ℝ) :=
  (∑ m ∈ range N, gridDiag z c m) +
  (∑ l ∈ range N, ∑ m ∈ range l, gridCross z c l m) -
  (∑ l ∈ range N, ∑ m ∈ range N, gridReflect z c d l m)

/-- Scalar profile on the same grid, with both orientations of each reflected pair. -/
def realGrid (N : ℕ) (z c : ℕ → ℝ) :=
  (∑ m ∈ range N, (gridDiag z c m - gridReflect z c c m m)) +
  ∑ l ∈ range N, ∑ m ∈ range l,
    (gridCross z c l m - gridReflect z c c l m - gridReflect z c c m l)

private theorem split_square (h : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ range N, ∑ l ∈ range N, h m l) =
    (∑ m ∈ range N, h m m) + ∑ l ∈ range N, ∑ m ∈ range l, (h l m + h m l) := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, sum_add_distrib]
    simp only [sum_add_distrib] at ih
    rw [ih]
    ring

theorem labelGrid_common (N : ℕ) (z c : ℕ → ℝ) :
    labelGrid N z c c = realGrid N z c := by
  unfold labelGrid realGrid
  rw [split_square]
  simp only [sum_sub_distrib, sum_add_distrib]
  ring

theorem labelGrid_congr {N : ℕ} {z c d c' d' : ℕ → ℝ}
    (hc : ∀ m, m < N → c m = c' m) (hd : ∀ m, m < N → d m = d' m) :
    labelGrid N z c d = labelGrid N z c' d' := by
  unfold labelGrid
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sum_congr rfl fun m hm => ?_
    rw [gridDiag, gridDiag, hc m (mem_range.mp hm)]
  · refine sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
    have hw := mem_range.mp hl
    rw [gridCross, gridCross, hc l hw, hc m ((mem_range.mp hm).trans hw)]
  · refine sum_congr rfl fun l hl => sum_congr rfl fun m hm => ?_
    rw [gridReflect, gridReflect, hc l (mem_range.mp hl), hd m (mem_range.mp hm)]

/-- The adjusted diagonal is the A-kernel diagonal minus the Gamma
correction log(2πe) times half the weighted reciprocal width. -/
theorem gridDiag_gamma (z c : ℕ → ℝ) (m : ℕ) (hp : 0 < z m) (hz : z m < z (m+1)) :
    gridDiag z c m =
      let a := cellLeft z m
      let b := cellRight z m
      let r := b-a
      (c m)^2 / 2 * ((1 - eulerMascheroniConstant)*r + Spectral93.F b -
        Spectral93.F a - Spectral93.F r) - log (2*π*exp 1)/2 * ((c m)^2*r) := by
  have ha : 0 < cellLeft z m := one_div_pos.mpr (hp.trans hz)
  have hab : cellLeft z m < cellRight z m := one_div_lt_one_div_of_lt hp hz
  dsimp only
  rw [gridDiag, diagonalSource, Spectral93.diagonal_eq ha hab, Spectral93.diagonal,
      log_mul (by positivity : (2:ℝ)*π ≠ 0) (exp_pos 1).ne', log_exp]
  ring

/-- The reflected kernel is invariant under simultaneous exchange of
labels and pieces. This verifies the ordered-pair normalization. -/
theorem gridReflect_symm (z c d : ℕ → ℝ) (l m : ℕ)
    (hl : 0 < z l) (hl' : z l < z (l+1)) (hm : 0 < z m) (hm' : z m < z (m+1)) :
    gridReflect z c d l m = gridReflect z d c m l := by
  have la : 0 < cellLeft z l := one_div_pos.mpr (hl.trans hl')
  have ma : 0 < cellLeft z m := one_div_pos.mpr (hm.trans hm')
  have lb : cellLeft z l < cellRight z l := one_div_lt_one_div_of_lt hl hl'
  have mb : cellLeft z m < cellRight z m := one_div_lt_one_div_of_lt hm hm'
  unfold gridReflect reflectionSource
  rw [Spectral93.reflection_integral la (la.trans lb) ma mb.le,
      Spectral93.reflection_integral ma (ma.trans mb) la lb.le]
  unfold Spectral93.reflection
  simp only [add_comm (cellRight z m), add_comm (cellLeft z m)]
  ring

#print axioms labelGrid_common
#print axioms labelGrid_congr
#print axioms gridDiag_gamma
#print axioms gridReflect_symm
end
end Global366.SlotEnergy
