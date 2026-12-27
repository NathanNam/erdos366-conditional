import PivotCounts

/-! Finite algebra of the mean increase in E2. Each rank-two input
specifies a slot and a raw pivot valuation. The rank charge here is
defined by the monomial layer formula, and the full-list charge by
the prescribed determinant increment. Identifying actual local
valuations with these formulas is a separate step. -/
namespace Global366.PivotMean
open Orders
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type} (D : Data ι)

namespace Data

def pivots : List (ι × ℝ) → ℝ
  | [] => 0
  | (i,x) :: L => D.discount i * x + pivots L

variable [Fintype ι] [DecidableEq ι]

/-- Start with rank-two orders a. Before each increase at i, the
determinant valuation input is z at the current orders. -/
def rank (n : ℕ) (a : ι → ℝ) : List (ι × ℝ) → ℝ
  | [] => 0
  | (i,x) :: L =>
    D.discount i * layer n x (D.z a i) + rank n (inc a i) L

/-- Start with mean orders m. Each additional full list increases
one mean by one and uses the rank n+1 determinant increment. -/
def full (n : ℕ) (m : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: M =>
    D.discount i * ((n+1:ℝ) * D.z m i) + full n (inc m i) M

theorem rank_eq (n : ℕ) (a : ι → ℝ) (L : List (ι × ℝ)) :
    D.rank n a L =
      J n * (D.pivots L - (D.C (finish a (L.map Prod.fst)) - D.C a)/2) +
      (n+1:ℝ)*((n:ℝ)/2)^2 * (D.C (finish a (L.map Prod.fst)) - D.C a) := by
  induction L generalizing a with
  | nil => simp [rank,pivots,finish]
  | cons h L ih =>
    obtain ⟨i,x⟩ := h
    rw [rank,pivots,ih,List.map_cons,finish,layer_eq,D.C_inc]
    ring

theorem full_eq (n : ℕ) (m : ι → ℝ) (M : List ι) :
    D.full n m M = (n+1:ℝ) * (D.C (finish m M) - D.C m) := by
  induction M generalizing m with
  | nil => simp [full,finish]
  | cons i M ih =>
    rw [full,ih,finish,D.C_inc]
    ring

end Data

variable [Fintype ι] [DecidableEq ι]

/-- Arbitrary processing orders within each of the two stages.
The first list starts at zero, the second at the attained means na/2. -/
theorem w10 (n : ℕ) (a t : ι → ℝ) (L : List (ι × ℝ)) (M : List ι)
    (ha : finish 0 (L.map Prod.fst) = a)
    (ht : finish (fun i => (n:ℝ)/2*a i) M = fun i => (n:ℝ)*t i) :
    D.rank n 0 L + D.full n (fun i => (n:ℝ)/2*a i) M =
      J n*(D.pivots L - D.C a / 2) + (n+1:ℝ)*D.C (fun i => (n:ℝ)*t i) := by
  rw [D.rank_eq,D.full_eq,ha,ht,D.C_zero,D.C_scale a ((n:ℝ)/2)]
  ring

/-- With integral trace orders, the second list consists exactly of the
offset prescribed by the symmetric monomial orders at each slot. -/
theorem w10_counts (n : ℕ) (a t : ι → ℕ) (L : List (ι × ℝ)) (M : List ι)
    (he : Even n) (ht : ∀ i, a i ≤ 2*t i)
    (hL : ∀ i, (L.map Prod.fst).count i = a i)
    (hM : ∀ i, M.count i = offset n (a i) (t i)) :
    D.rank n 0 L + D.full n (fun i => (n:ℝ)/2*a i) M =
      J n*(D.pivots L - D.C (fun i => (a i:ℝ)) / 2) +
      (n+1:ℝ)*D.C (fun i => (n:ℝ)*t i) := by
  apply w10 D n (fun i => (a i:ℝ)) (fun i => (t i:ℝ)) L M
  · funext i
    simp [finish_count,hL]
  · funext i
    rw [finish_count,hM,offset_cast he (ht i)]
    ring

end
end Global366.PivotMean
open Global366.PivotMean
#print axioms Data.rank_eq
#print axioms Data.full_eq
#print axioms w10
#print axioms w10_counts
