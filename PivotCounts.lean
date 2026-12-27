import BriefOrdersPivot

/-! The scalar contact sum for finitely many slots. Symmetry is required
after applying the discount of the reading slot. No geometric construction
of the slots or their contact matrix is assumed here. -/
namespace Global366.PivotMean
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Data (ι : Type) where
  discount : ι → ℝ
  raw : ι → ι → ℝ
  discount_nonneg : ∀ i, 0 ≤ discount i
  raw_nonneg : ∀ i j, 0 ≤ raw i j
  diag : ∀ i, raw i i = 0
  symmetry : ∀ i j, discount i * raw i j = discount j * raw j i

variable {ι : Type}

/-- Increase only slot i by one. -/
def inc [DecidableEq ι] (a : ι → ℝ) (i j : ι) := a j + if j = i then 1 else 0

def finish [DecidableEq ι] (a : ι → ℝ) : List ι → (ι → ℝ)
  | [] => a
  | i :: L => finish (inc a i) L

theorem finish_count [DecidableEq ι] (a : ι → ℝ) (L : List ι) (j : ι) :
    finish a L j = a j + L.count j := by
  induction L generalizing a with
  | nil => simp [finish]
  | cons i L ih =>
    rw [finish,ih,List.count_cons]
    by_cases h : i = j
    · subst i
      simp [inc]
      ring
    · simp [inc,h,Ne.symm h]

namespace Data
variable (D : Data ι)

def contact (i j : ι) := D.discount i * D.raw i j

theorem contact_nonneg (i j : ι) : 0 ≤ D.contact i j :=
  mul_nonneg (D.discount_nonneg i) (D.raw_nonneg i j)

theorem contact_symm (i j : ι) : D.contact i j = D.contact j i := D.symmetry i j

theorem contact_diag (i : ι) : D.contact i i = 0 := by simp [contact,D.diag]

variable [Fintype ι]

def z (a : ι → ℝ) (i : ι) : ℝ := ∑ j, D.raw i j * a j

def row (a : ι → ℝ) (i : ι) : ℝ := ∑ j, D.contact i j * a j

def C (a : ι → ℝ) : ℝ := (∑ i, D.row a i * a i) / 2

theorem double_sum (a : ι → ℝ) :
    D.C a = (∑ i, ∑ j, D.contact i j * a j * a i)/2 := by
  simp only [C,row,sum_mul]

theorem row_eq (a : ι → ℝ) (i : ι) : D.row a i = D.discount i * D.z a i := by
  simp only [row,z,contact,mul_sum,mul_assoc]

theorem C_zero : D.C 0 = 0 := by simp [C]

theorem C_scale (a : ι → ℝ) (k : ℝ) : D.C (fun i => k * a i) = k^2 * D.C a := by
  rw [D.double_sum,D.double_sum,← mul_div_assoc]
  simp only [mul_sum]
  congr 1
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  ring

variable [DecidableEq ι]

theorem z_other (a : ι → ℝ) (i : ι) :
    D.z a i = ∑ j ∈ univ.erase i, D.raw i j * a j := by
  rw [z,← add_sum_erase _ _ (mem_univ i),D.diag,zero_mul,zero_add]

theorem row_inc (a : ι → ℝ) (i j : ι) :
    D.row (inc a i) j = D.row a j + D.contact j i := by
  simp [row,inc,mul_add,mul_ite,sum_add_distrib]

/-- Each unordered pair first contributes when its later layer is added. -/
theorem C_inc (a : ι → ℝ) (i : ι) :
    D.C (inc a i) = D.C a + D.discount i * D.z a i := by
  have h (j : ι) :
      D.row (inc a i) j * inc a i j =
        D.row a j * a j + D.contact i j * a j + if j = i then D.row a i else 0 := by
    rw [D.row_inc,D.contact_symm j i]
    by_cases he : j = i
    · subst j
      simp [inc,D.contact_diag]
      ring
    · simp [inc,he,add_mul]
  rw [← D.row_eq,C,C]
  simp only [h,sum_add_distrib]
  rw [sum_ite_eq',ite_eq_left (mem_univ i)]
  unfold row
  ring

theorem increment_other (a : ι → ℝ) (i : ι) :
    D.C (inc a i) - D.C a = ∑ j ∈ univ.erase i, D.contact i j * a j := by
  rw [D.C_inc,add_sub_cancel_left,D.z_other]
  simp only [mul_sum,contact,mul_assoc]

end Data
end
end Global366.PivotMean
open Global366.PivotMean
#print axioms finish_count
#print axioms Data.double_sum
#print axioms Data.contact_nonneg
#print axioms Data.C_scale
#print axioms Data.z_other
#print axioms Data.C_inc
#print axioms Data.increment_other
