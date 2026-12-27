import BriefArch
import BriefPair
import BriefMass

/-! Endpoint form of the scalar trace energy. All pairs are ordered.
Here R and B are the linear forms in reciprocal and frequency coordinates. -/
namespace Global366.Fixed
open Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def R : ℝ := ∑ i ∈ range 96, jump i / pos i
def B : ℝ := ∑ i ∈ range 96, -(jump i * log (pos i))
def linear : ℝ := ∑ i ∈ range 96, sqJump i * Spectral93.F (1/(pos i:ℝ))
def quadratic (i l : ℕ) : ℝ :=
  jump i * jump l * (Spectral93.F |1/(pos i:ℝ)-1/(pos l:ℝ)| -
    Spectral93.F (1/(pos i:ℝ)+1/(pos l:ℝ)))
def Q : ℝ := ∑ i ∈ range 96, ∑ l ∈ range 96, quadratic i l
def A : ℝ := linear/2 - G*S/2 + Q/4
def W : ℝ := A + B*R - PrimeTrace.cost (fun p => log p)

theorem linear_eq : (∑ i ∈ range 96, diag i) = 2*linear := by
  rw [linear,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [diag,F_recip]
  ring

private def product (i l : ℕ) : ℝ :=
  -(jump i * log (pos i)) * (jump l / pos l)

theorem product_eq : (∑ i ∈ range 96, ∑ l ∈ range 96, product i l) = B*R := by
  simp only [B,R,Finset.sum_mul,Finset.mul_sum,product]
  exact sum_comm

theorem pair_row (i l : ℕ) (hi : i < 96) (hl : l < 96) :
    pair i l = quadratic i l + 2 * product i l + 2 * product l i := by
  have he : Spectral93.F |1/(pos i:ℝ)-1/(pos l:ℝ)| -
      Spectral93.F (1/(pos i:ℝ)+1/(pos l:ℝ)) -
      2 * (log (pos i) / pos l + log (pos l) / pos i) = kernel (pos i) (pos l) :=
    pair_eq _ _ (pos_bounds i hi).1 (pos_bounds l hl).1
  rw [pair,← he,quadratic,product,product]
  ring

theorem Z_eq : Z = 2*linear + Q + 4*(B*R) := by
  have hflip : (∑ i ∈ range 96, ∑ l ∈ range 96, product l i) = B*R := by
    rw [sum_comm,product_eq]
  have hp : (∑ i ∈ range 96, ∑ l ∈ range 96, pair i l) =
      ∑ i ∈ range 96, ∑ l ∈ range 96, (quadratic i l + 2 * product i l + 2 * product l i) := by
    refine sum_congr rfl (fun i hi => sum_congr rfl (fun l hl => ?_))
    exact pair_row i l (mem_range.mp hi) (mem_range.mp hl)
  rw [Z,linear_eq,hp]
  simp only [sum_add_distrib,← mul_sum]
  rw [product_eq,hflip,Q]
  ring

theorem identity : 4*W = Z - 2*G*S - 4*PrimeTrace.cost (fun p => log p) := by
  rw [W,A,Z_eq]
  ring

end
end Global366.Fixed
#print axioms Global366.Fixed.identity
