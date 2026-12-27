import TraceMajorant

/-! Symmetric monomial orders in E2. The algebraic moments hold at
every degree. Evenness makes the orders integral for the trace data. -/
namespace Global366.Orders
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def J (n : ℕ) : ℝ := (n:ℝ)*(n+1)*(n+2)/6

def q (n : ℕ) (a t : ℝ) (i : ℕ) : ℝ := n*t + a*((i:ℝ)-n/2)

def offset (n a t : ℕ) : ℕ := n/2 * (2*t-a)
def order (n a t i : ℕ) := offset n a t + a*i

theorem offset_cast {n a t : ℕ} (he : Even n) (ht : a ≤ 2*t) :
    (offset n a t:ℝ) = (n:ℝ)*t - n*a/2 := by
  obtain ⟨k,rfl⟩ := he
  rw [offset,show (k+k)/2=k by omega,Nat.cast_mul,Nat.cast_sub ht]
  push_cast
  ring

theorem order_cast {n a t : ℕ} (he : Even n) (ht : a ≤ 2*t) (i : ℕ) :
    (order n a t i:ℝ) = q n a t i := by
  rw [order,Nat.cast_add,offset_cast he ht,Nat.cast_mul,q]
  ring

theorem order_step (n a t i : ℕ) :
    order n a t (i+1) = order n a t i + a := by
  unfold order
  ring

theorem trace_order {u X : ℝ} (hX : 5 ≤ X) (hu : 0 < u)
    {n : ℕ} (he : Even n) (i : ℕ) :
    (order n (orderAt (1/u)) (Trace.cut X u).toNat i:ℝ) =
      q n (orderAt (1/u)) (Trace.cut X u:ℝ) i := by
  have h := Trace.order_le_twice hX hu
  have h' := (Trace.cut_bounds X u).1
  have ht : orderAt (1/u) ≤ 2 * (Trace.cut X u).toNat := by omega
  have hcast : ((Trace.cut X u).toNat:ℝ) = (Trace.cut X u:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h']
  rw [order_cast he ht,hcast]

private theorem poly_sum (n : ℕ) (A B C : ℝ) (f : ℕ → ℝ)
    (h : ∀ i, i ≤ n → f i = A*(i:ℝ)^2 + B*i + C) :
    (∑ i ∈ range (n+1), f i) =
      A*((n:ℝ)*(n+1)*(2*n+1)/6) + B*(n*(n+1:ℝ)/2) + C*(n+1) := by
  induction n with
  | zero => simp [h 0 (by omega)]
  | succ k ih =>
    rw [sum_range_succ,ih (fun i hi => h i (by omega)),h (k+1) le_rfl]
    push_cast
    ring

theorem index_moment (n : ℕ) :
    (∑ i ∈ range (n+1), (i:ℝ)*(2*i-n)) = J n := by
  refine (poly_sum n 2 (-(n:ℝ)) 0 _ (fun i _ => by ring)).trans ?_
  unfold J
  ring

theorem centered_moment (n : ℕ) :
    2*(∑ i ∈ range (n+1), ((i:ℝ)-n/2)^2) = J n := by
  rw [poly_sum n 1 (-(n:ℝ)) ((n:ℝ)^2/4) (fun i => ((i:ℝ)-n/2)^2) (fun i _ => by ring)]
  unfold J
  ring

theorem order_sum (n : ℕ) (a t : ℝ) :
    (∑ i ∈ range (n+1), q n a t i) = (n+1:ℝ)*n*t := by
  refine (poly_sum n 0 a (n*t-a*n/2) (q n a t) (fun i _ => by unfold q; ring)).trans ?_
  ring

theorem weighted_sum (n : ℕ) (a t : ℝ) :
    (∑ i ∈ range (n+1), q n a t i * (2*(i:ℝ)-n)) = J n * a := by
  refine (poly_sum n (2*a) (2*n*t-2*a*n) ((a/2-t)*(n:ℝ)^2)
    (fun i => q n a t i * (2*(i:ℝ)-n)) (fun i _ => by unfold q; ring)).trans ?_
  unfold J
  ring

theorem aligned (n : ℕ) (a t b u : ℝ) :
    (∑ i ∈ range (n+1), q n a t i * q n b u i) =
      (n+1:ℝ)*n^2*t*u + J n/2*a*b := by
  refine (poly_sum n (a*b) (n*(a*u+b*t-a*b)) ((n:ℝ)^2*(t-a/2)*(u-b/2))
    (fun i => q n a t i * q n b u i) (fun i _ => by unfold q; ring)).trans ?_
  unfold J
  ring

theorem reversed (n : ℕ) (a t b u : ℝ) :
    (∑ i ∈ range (n+1), q n a t i * q n b u (n-i)) =
      (n+1:ℝ)*n^2*t*u - J n/2*a*b := by
  have h : ∀ i ∈ range (n+1), q n b u (n-i) = q n (-b) u i := by
    intro i hi
    have hlt := mem_range.mp hi
    unfold q
    rw [Nat.cast_sub (by omega : i ≤ n)]
    ring
  rw [sum_congr rfl (fun i hi => congrArg (q n a t i * ·) (h i hi)),aligned]
  ring

theorem order_squares (n : ℕ) (a t : ℝ) :
    (∑ i ∈ range (n+1), (q n a t i)^2) =
      (n+1:ℝ)*(n*t)^2 + J n*a^2/2 := by
  simp only [sq]
  rw [aligned]
  ring

theorem trace_factor {n : ℕ} (hn : 0 < n) :
    (n+1:ℝ)*n^2/J n = 6*n/(n+2:ℝ) ∧ (n+1:ℝ)*n^2/J n < 6 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (n+1:ℝ)*n^2/J n = 6*n/(n+2:ℝ) := by
    unfold J
    field_simp
  refine ⟨e,e.trans_lt ?_⟩
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

theorem low_degree_rows :
    ([2,1,0].map (order 2 1 1) = [3,2,1]) ∧
    ([2,1,0].map (order 2 2 1) = [4,2,0]) ∧
    ([4,3,2,1,0].map (order 4 1 1) = [6,5,4,3,2]) ∧
    ([4,3,2,1,0].map (order 4 2 1) = [8,6,4,2,0]) := by decide

theorem low_degree_indices : J 2 = 4 ∧ J 4 = 20 := by norm_num [J]

end
end Global366.Orders
#print axioms Global366.Orders.offset_cast
#print axioms Global366.Orders.order_cast
#print axioms Global366.Orders.order_step
#print axioms Global366.Orders.trace_order
#print axioms Global366.Orders.index_moment
#print axioms Global366.Orders.centered_moment
#print axioms Global366.Orders.order_sum
#print axioms Global366.Orders.weighted_sum
#print axioms Global366.Orders.aligned
#print axioms Global366.Orders.reversed
#print axioms Global366.Orders.order_squares
#print axioms Global366.Orders.trace_factor
#print axioms Global366.Orders.low_degree_rows
#print axioms Global366.Orders.low_degree_indices
