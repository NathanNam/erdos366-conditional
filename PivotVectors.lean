import PivotAttain
import PivotMultiply
import PivotAlign

/-! The determinant-one change of basis permutes integral column vectors.
It preserves all earlier row constraints and the entire set of values
read on the next layer. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} {A : Type} [CommRing A]

/-- Outside the first n+1 coordinates, leave the vector unchanged. -/
def transform (n : ℕ) (a b c d : A) (u : ℕ → A) (i : ℕ) : A :=
  if i ≤ n then applyRow n (rho n a b c d) i u else u i

theorem apply_change (n i : ℕ) (a b c d e f g h : A) (hi : i ≤ n) (u : ℕ → A) :
    applyRow n (rho n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h)) i u =
      applyRow n (rho n a b c d) i (transform n e f g h u) := by
  simp only [applyRow,rho,entry_mul n i _ a b c d e f g h hi,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [transform,ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj)),applyRow,mul_sum]
  exact sum_congr rfl fun l _ => mul_assoc _ _ _

theorem transform_comp (n : ℕ) (a b c d e f g h : A) (u : ℕ → A) :
    transform n a b c d (transform n e f g h u) =
      transform n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) u := by
  funext i
  by_cases hi : i ≤ n
  · conv_rhs => rw [transform,ite_eq_left hi]
    rw [transform,ite_eq_left hi,apply_change n i a b c d e f g h hi u]
  · simp [transform,hi]

theorem transform_one (n : ℕ) (u : ℕ → A) : transform n 1 0 0 1 u = u := by
  funext i
  rw [transform]
  split
  next hi =>
    rw [applyRow,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_iff.mpr hi))]
    · simp [rho,entry_one]
    · intro j _ hj
      simp [rho,entry_one,Ne.symm hj]
  next => rfl

/-- The adjugate works over A itself, before evaluating at any slot. -/
theorem transform_inverse (n : ℕ) (e f g h : A) (he : e*h-f*g = 1) (u : ℕ → A) :
    transform n e f g h (transform n h (-f) (-g) e u) = u ∧
    transform n h (-f) (-g) e (transform n e f g h u) = u := by
  constructor <;> rw [transform_comp]
  · rw [show e*h+f*(-g) = 1 by rw [← he]; ring,
      show e*(-f)+f*e = 0 by ring,show g*h+h*(-g) = 0 by ring,
      show g*(-f)+h*e = 1 by rw [← he]; ring,transform_one]
  · rw [show h*e+(-f)*g = 1 by rw [← he]; ring,
      show h*f+(-f)*h = 0 by ring,show (-g)*e+e*g = 0 by ring,
      show (-g)*f+e*h = 1 by rw [← he]; ring,transform_one]

def transformEquiv (n : ℕ) (e f g h : A) (he : e*h-f*g = 1) : (ℕ → A) ≃ (ℕ → A) where
  toFun := transform n e f g h
  invFun := transform n h (-f) (-g) e
  left_inv u := (transform_inverse n e f g h he u).2
  right_inv u := (transform_inverse n e f g h he u).1

theorem before_change (P : Point p A) (n k i : ℕ) (a b c d e f g h : A) (u : ℕ → A) :
    Before P n (rho n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h)) k i u ↔
      Before P n (rho n a b c d) k i (transform n e f g h u) := by
  unfold Before Vanish
  apply and_congr
  · refine forall_congr' fun l => forall_congr' fun hl => ?_
    rw [apply_change n l a b c d e f g h hl u]
  · refine forall_congr' fun l => forall_congr' fun _ => forall_congr' fun hl => ?_
    rw [apply_change n l a b c d e f g h hl u]

theorem output_change (P : Point p A) (n k i : ℕ) (a b c d e f g h : A)
    (hi : i ≤ n) (he : e*h-f*g = 1) (t : ℂ_[p]) :
    Output P n (rho n (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h)) k i t ↔
      Output P n (rho n a b c d) k i t := by
  constructor
  · rintro ⟨u,hu,v,hv,ht⟩
    rw [before_change] at hu
    rw [apply_change n i a b c d e f g h hi u] at hv
    exact ⟨_,hu,v,hv,ht⟩
  · rintro ⟨u,hu,v,hv,ht⟩
    let w := transform n h (-f) (-g) e u
    have hw : transform n e f g h w = u := (transform_inverse n e f g h he u).1
    refine ⟨w,?_,v,?_,ht⟩
    · rwa [before_change,hw]
    · rwa [apply_change n i a b c d e f g h hi w,hw]

end
end Global366.SymStep
#print axioms Global366.SymStep.apply_change
#print axioms Global366.SymStep.transform_comp
#print axioms Global366.SymStep.transform_one
#print axioms Global366.SymStep.transform_inverse
#print axioms Global366.SymStep.transformEquiv
#print axioms Global366.SymStep.before_change
#print axioms Global366.SymStep.output_change
