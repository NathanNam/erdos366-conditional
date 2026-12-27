import PivotVectors
import PivotScale

/-! The unaligned input kernel has the explicit basis induced by
the rank-two step. Integral coordinates in this basis are unique. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} {A : Type} [CommRing A]

theorem transform_diagonal (n : ℕ) (t : A) (u : ℕ → A) (i : ℕ) :
    transform n t 0 0 1 u i = if i ≤ n then t^i * u i else u i := by
  rw [transform]
  split
  next hi =>
    rw [applyRow,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_iff.mpr hi))]
    · simp [rho,entry_diagonal]
    · intro j _ hj
      simp [rho,entry_diagonal,Ne.symm hj]
  next => rfl

theorem diagonal_image (n : ℕ) (t : A) (u : ℕ → A) :
    (∀ i ≤ n, t^i ∣ u i) ↔ ∃ v, transform n t 0 0 1 v = u := by
  constructor
  · intro hu
    have hs (i : ℕ) : ∃ x : A, (if i ≤ n then t^i*x else x) = u i := by
      split
      next hi =>
        obtain ⟨x,hx⟩ := hu i hi
        exact ⟨x,hx.symm⟩
      next => exact ⟨_,rfl⟩
    choose v hv using hs
    exact ⟨v,funext fun i => (transform_diagonal n t v i).trans (hv i)⟩
  · rintro ⟨v,rfl⟩ i hi
    rw [transform_diagonal,ite_eq_left hi]
    exact dvd_mul_right _ _

theorem diagonal_injective (P : Point p A) (n : ℕ) :
    Function.Injective (transform n P.ξ 0 0 1) := by
  intro u v huv
  funext i
  have h := congrFun huv i
  rw [transform_diagonal,transform_diagonal] at h
  split at h
  · exact P.reg.pow _ h
  · exact h

theorem basis_step (n : ℕ) (t e f g h : A) (u : ℕ → A) :
    transform n (e*t) f (g*t) h u = transform n e f g h (transform n t 0 0 1 u) := by
  rw [transform_comp]
  simp

/-- Every original input satisfying the new row orders is obtained
uniquely by the aligned rank-two basis change followed on its right
by diag(ξ,1). Coordinates above n are preserved on both sides. -/
theorem kernel_basis (P : Point p A) (n : ℕ) (a b c d e f g h : A)
    (hdet : P.θ (a*d-b*c) ≠ 0) (he : e*h-f*g = 1) (hf : P.θ (a*f+b*h) = 0)
    (u : ℕ → A) :
    (∀ i ≤ n, P.ξ^i ∣ applyRow n (rho n a b c d) i u) ↔
      ∃! v, transform n (e*P.ξ) f (g*P.ξ) h v = u := by
  rw [← align_det P a b c d e f g h he hf] at hdet
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hdet
  have ht := rho_tri n hf hx hy (c*e+d*g)
  have hs : Function.Surjective (transform n e f g h) := (transformEquiv n e f g h he).surjective
  have hinj : Function.Injective (transform n e f g h) := (transformEquiv n e f g h he).injective
  obtain ⟨w,rfl⟩ := hs u
  have hc :
      (∀ i ≤ n, P.ξ^i ∣ applyRow n (rho n a b c d) i (transform n e f g h w)) ↔
      (∀ i ≤ n, P.ξ^i ∣ w i) := by
    rw [← ht.final_kernel w]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [apply_change n i a b c d e f g h hi]
  rw [hc,diagonal_image]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨v,basis_step ..,fun y hy' => ?_⟩
    dsimp only at hy'
    rw [basis_step] at hy'
    exact diagonal_injective P n (hinj hy')
  · rintro ⟨v,hv,_⟩
    rw [basis_step] at hv
    exact ⟨v,hinj hv⟩

/-- The prior i*j factors are retained on the left. After the new i
layers, the original coordinates have the same explicit basis. -/
theorem raw_kernel_basis (P : Point p A) (n j : ℕ) (a b c d e f g h : A)
    (hdet : P.θ (a*d-b*c) ≠ 0) (he : e*h-f*g = 1) (hf : P.θ (a*f+b*h) = 0)
    (u : ℕ → A) :
    (∀ i ≤ n, P.ξ^(i*(j+1)) ∣ applyRow n (residual P n j a b c d) i u) ↔
      ∃! v, transform n (e*P.ξ) f (g*P.ξ) h v = u := by
  rw [← kernel_basis P n a b c d e f g h hdet he hf u]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [row_remove,Nat.mul_add,Nat.mul_one,pow_add,(P.reg.pow _).dvd_cancel_left]

/-- A single integral basis change works for every degree and every
prior order in this residual model. -/
theorem exists_kernel_basis (P : Point p A) (a b c d : A) (hdet : P.θ (a*d-b*c) ≠ 0) :
    ∃ e f g h : A, e*h-f*g = 1 ∧ P.θ (a*f+b*h) = 0 ∧
      (∀ x y : A, ‖P.θ (a*x+b*y)‖ ≤ ‖P.θ (a*e+b*g)‖) ∧
      ∀ (n j : ℕ) (u : ℕ → A),
        (∀ i ≤ n, P.ξ^(i*(j+1)) ∣ applyRow n (residual P n j a b c d) i u) ↔
          ∃! v, transform n (e*P.ξ) f (g*P.ξ) h v = u := by
  obtain ⟨e,f,g,h,he,hf,_,hmax,_⟩ := align P a b c d hdet
  exact ⟨e,f,g,h,he,hf,hmax,fun n j => raw_kernel_basis P n j a b c d e f g h hdet he hf⟩

end
end Global366.SymStep
#print axioms Global366.SymStep.transform_diagonal
#print axioms Global366.SymStep.diagonal_image
#print axioms Global366.SymStep.diagonal_injective
#print axioms Global366.SymStep.basis_step
#print axioms Global366.SymStep.kernel_basis
#print axioms Global366.SymStep.raw_kernel_basis
#print axioms Global366.SymStep.exists_kernel_basis
