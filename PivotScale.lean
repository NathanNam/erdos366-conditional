import PivotAttain

/-! Remove the layers already attained in rank two, and account for
a common denominator on both rows. All the divisibility tests are on
the cleared numerators. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} {A : Type} [CommRing A] {P : Point p A} {n : ℕ}

def residual (P : Point p A) (n j : ℕ) (a b c d : A) :=
  rho n (P.ξ^j*a) (P.ξ^j*b) c d

/-- The matrix has not been divided by ξ in this definition. -/
def rawBefore (P : Point p A) (n j : ℕ) (M : ℕ → ℕ → A) (k i : ℕ) (u : ℕ → A) :=
  (∀ l ≤ n, P.ξ^(l*j+min k l) ∣ applyRow n M l u) ∧
  ∀ l, i < l → l ≤ n → P.ξ^(l*j+(k+1)) ∣ applyRow n M l u

def rawValues (P : Point p A) (n j : ℕ) (M : ℕ → ℕ → A) (D : A) (k i : ℕ) : Set ℝ :=
  {x | ∃ u : ℕ → A, rawBefore P n j M k i u ∧ ∃ v : A,
    applyRow n M i u = P.ξ^(i*j+k) * v ∧ P.θ v ≠ 0 ∧ ord p (P.θ v / P.θ D ^ n) = x}

def rankValues (P : Point p A) (a b D : A) : Set ℝ :=
  {x | ∃ s t : A, P.θ (a*s+b*t) ≠ 0 ∧ ord p (P.θ (a*s+b*t) / P.θ D) = x}

theorem row_remove (P : Point p A) (n j : ℕ) (a b c d : A) (l : ℕ) (u : ℕ → A) :
    applyRow n (residual P n j a b c d) l u =
      P.ξ^(l*j)*applyRow n (rho n a b c d) l u := by
  simp only [applyRow,residual,rho,entry_scale_row,mul_sum,mul_assoc,← pow_mul,
    Nat.mul_comm j l]

theorem raw_stage (P : Point p A) (n j : ℕ) (a b c d : A) (k i : ℕ) (u : ℕ → A) :
    rawBefore P n j (residual P n j a b c d) k i u ↔ Before P n (rho n a b c d) k i u := by
  have he (l m : ℕ) :
      P.ξ^(l*j+m) ∣ applyRow n (residual P n j a b c d) l u ↔
      P.ξ^m ∣ applyRow n (rho n a b c d) l u := by
    rw [row_remove,pow_add,(P.reg.pow _).dvd_cancel_left]
  simp only [rawBefore,Before,Vanish,he]

theorem raw_final (P : Point p A) (n j : ℕ) (a b c d : A)
    (hb : P.θ b = 0) (ha : P.θ a ≠ 0) (hd : P.θ d ≠ 0) (u : ℕ → A) :
    (∀ i ≤ n, P.ξ^(i*(j+1)) ∣ applyRow n (residual P n j a b c d) i u) ↔
      (∀ l ≤ n, P.ξ^l ∣ u l) := by
  rw [← (rho_tri n hb ha hd c).final_kernel]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Nat.mul_add,Nat.mul_one,pow_add,row_remove,(P.reg.pow _).dvd_cancel_left]

theorem ord_div {v y : ℂ_[p]} {w : ℝ} (hv : v ≠ 0) (hy : VExact p.val y w) :
    ord p (v/y) = ord p v - w :=
  ((VExact.of_log hv).div hy).log_eq

theorem raw_iff (n j : ℕ) (a b c d D : A) (k i : ℕ) {w x : ℝ}
    (hw : VExact p.val (P.θ D) w) :
    x ∈ rawValues P n j (residual P n j a b c d) D k i ↔
    x + n*w ∈ values P n (rho n a b c d) k i := by
  constructor
  · rintro ⟨u,hu,v,hv,hz,rfl⟩
    rw [row_remove,pow_add,mul_assoc] at hv
    have he := (P.reg.pow (i*j)) hv
    refine ⟨P.θ v,⟨u,(raw_stage P n j a b c d k i u).mp hu,v,he,rfl⟩,hz,?_⟩
    rw [ord_div hz (hw.pow n),sub_add_cancel]
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,hz,he⟩
    refine ⟨u,(raw_stage P n j a b c d k i u).mpr hu,v,?_,hz,?_⟩
    · rw [row_remove,hv,pow_add,mul_assoc]
    · rw [ord_div hz (hw.pow n),he,add_sub_cancel_right]

theorem raw_least (n j : ℕ) (a b c d D : A) (k i : ℕ) {w x : ℝ}
    (hw : VExact p.val (P.θ D) w)
    (hv : IsLeast (values P n (rho n a b c d) k i) x) :
    IsLeast (rawValues P n j (residual P n j a b c d) D k i) (x-n*w) := by
  have h := @raw_iff p A _ P n j a b c d D k i w
  constructor
  · exact (@h _ hw).mpr (by rw [sub_add_cancel]; exact hv.1)
  · intro t ht
    exact sub_le_iff_le_add.mpr (hv.2 ((@h t hw).mp ht))

end
end Global366.SymStep
#print axioms Global366.SymStep.raw_stage
#print axioms Global366.SymStep.raw_final
#print axioms Global366.SymStep.raw_least
