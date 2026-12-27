import BriefOrders

/-! Arithmetic of the symmetric-power pivot calculation in E2.
The input at each active column is the diagonal valuation in the
source. The local kernel and evaluation statements are separate. -/
namespace Global366.Orders
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The input precision n(j+1) leaves n layers after division by ij. -/
theorem precision {n i : ℕ} (j : ℕ) (hi : i ≤ n) :
    n ≤ n*(j+1) - i*j := by
  rw [Nat.mul_add,Nat.mul_one]
  have := Nat.mul_le_mul_right j hi
  omega

/-- For a column l ≤ b and row i > b the column factor combines
with the entry factor to remove that column from the next layer. -/
theorem eliminated {b i l : ℕ} (hl : l ≤ b) (hb : b < i) :
    b < min b l + (i-l) := by omega

theorem advance (b l : ℕ) :
    min b l + (if b < l then 1 else 0) = min (b+1) l := by
  split <;> omega

def diagonal (n i : ℕ) (x z : ℝ) := i*x + ((n:ℝ)-i)*(z-x)

/-- At offset b the active monomial rows are exactly those with i > b. -/
def layer (n : ℕ) (x z : ℝ) :=
  ∑ b ∈ range n, ∑ i ∈ range (n+1), if b < i then diagonal n i x z else 0

theorem multiplicity (n : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ range n, ∑ i ∈ range (n+1), if b < i then f i else 0) =
      ∑ i ∈ range (n+1), i*f i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (range n).filter (fun b => b < i) = range i := by
    ext b
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

theorem first_moment (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)) = (n+1:ℝ)*n/2 := by
  have h : ∀ i : ℕ, q n 1 (1/2) i = i := fun i => by unfold q; ring
  have hs := order_sum n 1 (1/2)
  simp only [h] at hs
  rw [hs]
  ring

theorem pivot_moment (n : ℕ) (x z : ℝ) :
    (∑ i ∈ range (n+1), i*diagonal n i x z) =
      J n*(x-z/2) + (n+1:ℝ)*((n:ℝ)/2)^2*z := by
  have he (i : ℕ) : (i:ℝ)*diagonal n i x z =
      (i*(2*i-(n:ℝ)))*(x-z/2) + i*(n*z/2) := by
    unfold diagonal
    ring
  simp only [he]
  rw [sum_add_distrib,← sum_mul,← sum_mul,index_moment,first_moment]
  ring

theorem layer_eq (n : ℕ) (x z : ℝ) :
    layer n x z = J n*(x-z/2) + (n+1:ℝ)*((n:ℝ)/2)^2*z := by
  unfold layer
  rw [multiplicity n (fun i => diagonal n i x z),pivot_moment]

theorem discounted_layers {ι : Type} (S : Finset ι) (n : ℕ) (d x z : ι → ℝ) :
    (∑ k ∈ S, d k * layer n (x k) (z k)) =
      J n*((∑ k ∈ S, d k*x k) - (∑ k ∈ S, d k*z k)/2) +
      (n+1:ℝ)*((n:ℝ)/2)^2*(∑ k ∈ S, d k*z k) := by
  rw [sum_div,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [layer_eq]
  ring

theorem low_degree_layers (x z : ℝ) :
    layer 2 x z = 4*x+z ∧ layer 4 x z = 20*x+10*z := by
  rw [layer_eq,layer_eq,low_degree_indices.1,low_degree_indices.2]
  push_cast
  constructor <;> ring

end
end Global366.Orders
#print axioms Global366.Orders.precision
#print axioms Global366.Orders.eliminated
#print axioms Global366.Orders.advance
#print axioms Global366.Orders.multiplicity
#print axioms Global366.Orders.first_moment
#print axioms Global366.Orders.pivot_moment
#print axioms Global366.Orders.layer_eq
#print axioms Global366.Orders.discounted_layers
#print axioms Global366.Orders.low_degree_layers
