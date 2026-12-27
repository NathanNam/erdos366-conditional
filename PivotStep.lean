import PivotScale
import PivotVectors

/-! A single rank-two layer gives a complete block of degree-n readings.
We impose the previous row conditions on the original integral columns,
allow a common denominator, and take infima over all nonzero outputs. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {A : Type} [CommRing A]
variable {P : Point p A} {a b c d D : A} {w x z : ℝ}

def rankMin (P : Point p A) (a b D : A) : ℝ := sInf (rankValues P a b D)
def block (P : Point p A) (n j : ℕ) (a b c d D : A) : ℝ :=
  ∑ k ∈ range n, ∑ i ∈ range (n+1),
    if k < i then sInf (rawValues P n j (residual P n j a b c d) D k i) else 0

theorem best_rank {e g : A} (hx : VExact p.val (P.θ (a*e+b*g)) x)
    (hmax : ∀ s t : A, ‖P.θ (a*s+b*t)‖ ≤ ‖P.θ (a*e+b*g)‖)
    (hw : VExact p.val (P.θ D) w) :
    IsLeast (rankValues P a b D) (x-w) := by
  constructor
  · exact ⟨e,g,hx.ne,(hx.div hw).log_eq⟩
  · rintro _ ⟨s,t,hn,rfl⟩
    rw [ord_div hn hw]
    exact sub_le_sub ((VExact.of_log (p:=p.val) hn).bound_iff.mp
      (hx.bound.of_norm_le (hmax s t))) le_rfl

theorem aligned_minima (n j : ℕ) (hw : VExact p.val (P.θ D) w)
    (hz : VExact p.val (P.θ (a*d-b*c)) (z+2*w)) :
    IsLeast (rankValues P a b D) (rankMin P a b D) ∧
    ∀ k i : ℕ, k < i → i ≤ n →
      IsLeast (rawValues P n j (residual P n j a b c d) D k i)
        (Orders.diagonal n i (rankMin P a b D) z) := by
  obtain ⟨e,f,g,h,he,hf,hne,hmax,_⟩ := align P a b c d hz.ne
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) hne
  have hr := best_rank hu hmax hw
  have hmin : rankMin P a b D = u-w := hr.csInf_eq
  rw [hmin]
  refine ⟨hr,?_⟩
  intro k i hk hi
  have det : (a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g) = a*d-b*c := by
    linear_combination (a*d-b*c) * he
  have hd : VExact p.val (P.θ ((a*e+b*g)*(c*f+d*h)-(a*f+b*h)*(c*e+d*g))) (z+2*w) :=
    det.symm ▸ hz
  have h1 := least_monomial n hf hu hd hk hi
  have h2 : values P n (rho n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h)) k i =
      values P n (rho n a b c d) k i := by
    ext y
    simp only [values,Set.mem_ofPred_eq,output_change P n k i a b c d e f g h hi he]
  rw [h2] at h1
  have h3 := raw_least n j a b c d D k i hw h1
  have hs : Orders.diagonal n i u (z+2*w) - (n:ℝ)*w = Orders.diagonal n i (u-w) z := by
    unfold Orders.diagonal
    ring
  rwa [hs] at h3

theorem block_layer (n j : ℕ) (hw : VExact p.val (P.θ D) w)
    (hz : VExact p.val (P.θ (a*d-b*c)) (z+2*w)) :
    block P n j a b c d D = Orders.layer n (rankMin P a b D) z := by
  unfold block Orders.layer
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i hi
  split
  · next hk => exact ((aligned_minima n j hw hz).2 k i hk (Nat.lt_succ_iff.mp (mem_range.mp hi))).csInf_eq
  · rfl

theorem pivot_step (n j : ℕ) (hw : VExact p.val (P.θ D) w)
    (hz : VExact p.val (P.θ (a*d-b*c)) (z+2*w)) :
    block P n j a b c d D =
      Orders.J n * (rankMin P a b D - z/2) + (n+1:ℝ)*((n:ℝ)/2)^2*z := by
  rw [block_layer n j hw hz,Orders.layer_eq]

/-- Clearing the shifts t,t⁻¹ multiplies the first column by t².
The correction from the common denominator t cancels in the determinant. -/
theorem signed_step (n j : ℕ) (hw : VExact p.val (P.θ D) w)
    (hz : VExact p.val (P.θ (a*d-b*c)) z) :
    block P n j (D^2*a) b (D^2*c) d D =
      Orders.J n * (rankMin P (D^2*a) b D - z/2) + (n+1:ℝ)*((n:ℝ)/2)^2*z := by
  apply pivot_step n j hw
  rw [show D^2*a*d-b*(D^2*c) = (a*d-b*c)*D^2 by ring,map_mul,map_pow]
  simpa using hz.mul (hw.pow 2)

/-- Degree two, without any choice of special flag or prime. -/
theorem rank_three (j : ℕ) (hw : VExact p.val (P.θ D) w)
    (hz : VExact p.val (P.θ (a*d-b*c)) z) :
    block P 2 j (D^2*a) b (D^2*c) d D = 4*rankMin P (D^2*a) b D + z := by
  rw [signed_step 2 j hw hz,Orders.low_degree_indices.1]
  push_cast
  ring

end
end Global366.SymStep
#print axioms Global366.SymStep.best_rank
#print axioms Global366.SymStep.aligned_minima
#print axioms Global366.SymStep.block_layer
#print axioms Global366.SymStep.pivot_step
#print axioms Global366.SymStep.signed_step
#print axioms Global366.SymStep.rank_three
