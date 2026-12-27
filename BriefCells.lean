import BriefFinite
import BriefSBP

/-! Move from the endpoint computation to the 191 individual unit
frequency cells. The kernels below use reciprocal coordinates. -/
namespace Global366.Fixed
open Finset Real PrimeTrace Spectral93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def x (j : ℕ) : ℝ := 1/(j:ℝ)
def value (m : ℕ) : ℝ := d (m+1)
def cellSum (f : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range 191, value m * (f (m+1) - f (m+2))
def cellB : ℝ := cellSum (fun j => -log j)
def cellR : ℝ := cellSum x
def rect (f : ℝ → ℝ → ℝ) (a b c e : ℝ) : ℝ :=
  f b e - f b c - (f a e - f a c)
def K (a b : ℝ) : ℝ := F |a-b| - F (a+b)
def edge (m l : ℕ) : ℝ :=
  rect K (x (m+2)) (x (m+1)) (x (l+2)) (x (l+1))
def cellA : ℝ :=
  (∑ m ∈ range 191, (value m)^2 * (F (x (m+1)) - F (x (m+2)))) / 2
  - G * (∑ m ∈ range 191, (value m)^2 * (x (m+1) - x (m+2))) / 2
  + (∑ m ∈ range 191, ∑ l ∈ range 191, value m * value l * edge m l) / 4

theorem R_cells : R = cellR := by
  simpa only [R,cellR,cellSum,value,x,mul_one_div] using telescope x

theorem B_cells : B = cellB := by
  have h := telescope (fun j => -log j)
  simpa only [B,cellB,cellSum,value,mul_neg] using h

theorem S_cells : S = ∑ m ∈ range 191, (value m)^2 * (x (m+1) - x (m+2)) := by
  unfold S
  apply sum_congr rfl
  intro m _
  unfold value massTerm x
  push_cast
  field_simp
  ring

theorem Q_cells : Q = ∑ m ∈ range 191, ∑ l ∈ range 191, value m * value l * edge m l := by
  have h (j : ℕ) : (∑ i ∈ range 96, jump i * K (x j) (x (pos i))) =
      ∑ l ∈ range 191, value l * (K (x j) (x (l+1)) - K (x j) (x (l+2))) :=
    telescope (fun k => K (x j) (x k))
  let f (j : ℕ) := ∑ i ∈ range 96, jump i * K (x j) (x (pos i))
  calc
    Q = ∑ i ∈ range 96, jump i * f (pos i) := by
      simp only [Q,quadratic,f,K,x,mul_sum,mul_assoc]
    _ = _ := by
      rw [telescope]
      apply sum_congr rfl
      intro m _
      unfold f
      rw [h,h,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro l _
      simp only [edge,rect,value]
      ring

theorem A_cells : A = cellA := by
  have hl := telescope_sq (fun j => F (x j))
  unfold A cellA
  have he : linear = ∑ m ∈ range 191, (value m)^2 * (F (x (m+1)) - F (x (m+2))) := hl
  rw [he,S_cells,Q_cells]

def cellEnergy := cellA + cellB*cellR - PrimeTrace.cost (fun p => log p)
theorem W_cells : W = cellEnergy := by rw [W,A_cells,B_cells,R_cells,cellEnergy]

theorem cell_limit : cellEnergy ≤ 0.0039725 := W_cells ▸ energy

/-- On a single interval, the same-side kernel supplies the length term.
The reflection is subtracted, as required for the scalar profile. -/
theorem same_interval (a b t : ℝ) (hab : a ≤ b) :
    t^2*(F b-F a)/2 - G*(t^2*(b-a))/2 + t*t*rect K a b a b/4 =
      diagonal a b t - reflection a b t a b t := by
  unfold rect K G diagonal reflection
  rw [sub_self,sub_self,abs_zero,abs_of_nonneg (sub_nonneg.mpr hab),
    abs_of_nonpos (sub_nonpos.mpr hab),neg_sub]
  rw [show F 0 = 0 by simp [F]]
  ring

/-- This is the contribution from both orderings of a disjoint pair.
The touching case b = c is included. -/
theorem distinct_intervals (a b t c e u : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    t*u*rect K a b c e/4 + u*t*rect K c e a b/4 =
      cross a b t c e u - reflection a b t c e u - reflection c e u a b t := by
  have hbe := hbc.trans hce
  have hac := hab.trans hbc
  have hae := hac.trans hce
  unfold rect K cross reflection
  rw [abs_of_nonpos (sub_nonpos.mpr hbe),abs_of_nonpos (sub_nonpos.mpr hbc),
    abs_of_nonpos (sub_nonpos.mpr hae),abs_of_nonpos (sub_nonpos.mpr hac),
    abs_of_nonneg (sub_nonneg.mpr hbe),abs_of_nonneg (sub_nonneg.mpr hbc),
    abs_of_nonneg (sub_nonneg.mpr hae),abs_of_nonneg (sub_nonneg.mpr hac)]
  simp only [neg_sub]
  ring

end
end Global366.Fixed
#print axioms Global366.Fixed.cell_limit
#print axioms Global366.Fixed.same_interval
#print axioms Global366.Fixed.distinct_intervals
