import Log93

/-! Kernel evaluation of an upper bound using two nonnegative integers.
    No conversion to floating point or external arithmetic oracle. -/
namespace Global366.Fixed
open Finset
noncomputable section
set_option autoImplicit false

abbrev Pair := ℕ × ℕ
def read (z : Pair) : ℝ := ((z.1:ℝ) - z.2) / 10^20
def plus (a b : Pair) : Pair := (a.1 + b.1, a.2 + b.2)
def total (f : ℕ → Pair) : ℕ → Pair
  | 0 => (0,0)
  | n+1 => plus (total f n) (f n)

theorem read_plus (a b : Pair) : read (plus a b) = read a + read b := by
  simp only [plus, read, Nat.cast_add]
  ring

theorem read_total (f : ℕ → Pair) (n : ℕ) :
    read (total f n) = ∑ i ∈ range n, read (f i) := by
  induction n with
  | zero => simp [read,total]
  | succ n ih => rw [total,read_plus,ih,sum_range_succ]

theorem total_le {f : ℕ → Pair} {g : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, g i ≤ read (f i)) :
    ∑ i ∈ range n, g i ≤ read (total f n) := by
  rw [read_total]
  exact sum_le_sum (fun i hi => h i (mem_range.mp hi))

/-- The two numerators are scaled by 10^10. The result is scaled by 10^20. -/
def upper (a b d : ℕ) : Pair := (a*10^10/d+1, b*10^10/d)

theorem upper_le (a b d : ℕ) (hd : 0 < d) :
    ((a:ℝ) / 10^10 - (b:ℝ) / 10^10) / d ≤ read (upper a b d) := by
  have hp : 0 < (d:ℝ) := by positivity
  have ha : (a:ℝ)*10^10 ≤ ((↑(a*10^10/d : ℕ):ℝ)+1) * d := by
    exact_mod_cast (Nat.lt_mul_div_succ (a*10^10) hd).le.trans_eq (Nat.mul_comm d _)
  have hb : (↑(b*10^10/d : ℕ):ℝ) * d ≤ (b:ℝ)*10^10 := by
    exact_mod_cast Nat.div_mul_le_self (b*10^10) d
  apply (div_le_iff₀ hp).mpr
  simp only [read,upper,Nat.cast_add,Nat.cast_one]
  linarith only [ha,hb]

theorem estimate (a b d : ℕ) (hd : 0 < d) {x y : ℝ}
    (ha : x ≤ (a:ℝ) / 10^10) (hb : (b:ℝ)/10^10 ≤ y) :
    (x-y) / d ≤ read (upper a b d) :=
  (div_le_div_of_nonneg_right (sub_le_sub ha hb) (by positivity)).trans (upper_le a b d hd)

def Good (lo hi : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 384 →
    (lo n : ℝ) / 10^10 ≤ Real.log n ∧ Real.log n ≤ (hi n : ℝ) / 10^10
end
end Global366.Fixed
#print axioms Global366.Fixed.estimate
#print axioms Global366.Fixed.total_le
