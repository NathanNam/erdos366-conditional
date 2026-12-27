import PivotStep

/-! Finite precision for cleared coefficient lifts.  At row r the modulus
ξ^(r*(j+1)) suffices for all previous constraints and the next evaluation.
The uniform modulus ξ^(n*(j+1)) therefore suffices for every active row. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} {A : Type} [CommRing A]
variable {P : Point p A} {n j k i : ℕ} {M N : ℕ → ℕ → A}

/-- Homogeneous substitution descends to every principal quotient. -/
theorem rho_congr (n i l : ℕ) {s a b c d a' b' c' d' : A}
    (ha : s ∣ a-a') (hb : s ∣ b-b') (hc : s ∣ c-c') (hd : s ∣ d-d') :
    s ∣ rho n a b c d i l - rho n a' b' c' d' i l := by
  have h (x y : A) :
      s ∣ x-y ↔ Ideal.Quotient.mk (Ideal.span {s}) x = Ideal.Quotient.mk (Ideal.span {s}) y := by
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  rw [h,rho,rho,entry_map,entry_map,(h _ _).mp ha,(h _ _).mp hb,(h _ _).mp hc,(h _ _).mp hd]

def RowPrecision (P : Point p A) (n j : ℕ) (M N : ℕ → ℕ → A) : Prop :=
  ∀ r ≤ n, ∀ l ≤ n, P.ξ^(r*(j+1)) ∣ M r l - N r l

namespace RowPrecision
variable (h : RowPrecision P n j M N)
include h

theorem symm : RowPrecision P n j N M := by
  intro r hr l hl
  rw [← neg_sub]
  exact dvd_neg.mpr (h r hr l hl)

theorem row {r m : ℕ} (hr : r ≤ n) (hm : m ≤ r) (u : ℕ → A) :
    P.ξ^(r*j+m) ∣ applyRow n M r u - applyRow n N r u := by
  rw [applyRow,applyRow,← sum_sub_distrib]
  refine dvd_sum fun l hl => ?_
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  have he : r*j+m ≤ r*(j+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact (pow_dvd_pow _ he).trans (h r hr l (Nat.lt_succ_iff.mp (mem_range.mp hl)))

theorem before {u : ℕ → A} (hk : k < i) (hu : rawBefore P n j M k i u) :
    rawBefore P n j N k i u := by
  constructor
  · intro r hr
    simpa only [sub_sub_cancel] using
      dvd_sub (hu.1 r hr) (h.row hr (min_le_right k r) u)
  · intro r hir hr
    simpa only [sub_sub_cancel] using
      dvd_sub (hu.2 r hir hr) (h.row hr (show k+1 ≤ r by omega) u)

theorem subset (D : A) (hk : k < i) (hi : i ≤ n) :
    rawValues P n j M D k i ⊆ rawValues P n j N D k i := by
  rintro x ⟨u,hu,v,hv,hz,hx⟩
  have hd := h.row hi (show k+1 ≤ i by omega) u
  rw [← Nat.add_assoc,pow_succ] at hd
  obtain ⟨w,hw⟩ := hd
  have ht : P.θ (v-P.ξ*w) = P.θ v := by rw [map_sub,map_mul,P.dies,zero_mul,sub_zero]
  refine ⟨u,h.before hk hu,v-P.ξ*w,?_,by rwa [ht],by rwa [ht]⟩
  rw [mul_sub,← mul_assoc,← hw,← hv,sub_sub_cancel]

theorem values_eq (D : A) (hk : k < i) (hi : i ≤ n) :
    rawValues P n j M D k i = rawValues P n j N D k i :=
  Set.Subset.antisymm (h.subset D hk hi) (h.symm.subset D hk hi)
end RowPrecision

theorem rawValues_congr (P : Point p A) (n j : ℕ) (M N : ℕ → ℕ → A) (D : A)
    (h : ∀ r ≤ n, ∀ l ≤ n, P.ξ^(n*(j+1)) ∣ M r l - N r l)
    (hk : k < i) (hi : i ≤ n) : rawValues P n j M D k i = rawValues P n j N D k i := by
  have hr : RowPrecision P n j M N := fun r hr l hl =>
    (pow_dvd_pow _ (Nat.mul_le_mul_right (j+1) hr)).trans (h r hr l hl)
  exact hr.values_eq D hk hi

variable {a b c d a' b' c' d' : A}

theorem rho_rawValues_congr (P : Point p A) (n j : ℕ) (D : A)
    (ha : P.ξ^(n*(j+1)) ∣ a-a') (hb : P.ξ^(n*(j+1)) ∣ b-b')
    (hc : P.ξ^(n*(j+1)) ∣ c-c') (hd : P.ξ^(n*(j+1)) ∣ d-d')
    (hk : k < i) (hi : i ≤ n) :
    rawValues P n j (rho n a b c d) D k i = rawValues P n j (rho n a' b' c' d') D k i :=
  rawValues_congr P n j _ _ D (fun r _ l _ => rho_congr n r l ha hb hc hd) hk hi

/-- The top coefficients may be compared before removing their j factors. -/
theorem residual_rawValues_congr (P : Point p A) (n j : ℕ) (D : A)
    (ha : P.ξ^(n*(j+1)) ∣ P.ξ^j*a-P.ξ^j*a') (hb : P.ξ^(n*(j+1)) ∣ P.ξ^j*b-P.ξ^j*b')
    (hc : P.ξ^(n*(j+1)) ∣ c-c') (hd : P.ξ^(n*(j+1)) ∣ d-d')
    (hk : k < i) (hi : i ≤ n) :
    rawValues P n j (residual P n j a b c d) D k i =
      rawValues P n j (residual P n j a' b' c' d') D k i :=
  rho_rawValues_congr P n j D ha hb hc hd hk hi

theorem block_congr (P : Point p A) (n j : ℕ) (D : A)
    (ha : P.ξ^(n*(j+1)) ∣ P.ξ^j*a-P.ξ^j*a') (hb : P.ξ^(n*(j+1)) ∣ P.ξ^j*b-P.ξ^j*b')
    (hc : P.ξ^(n*(j+1)) ∣ c-c') (hd : P.ξ^(n*(j+1)) ∣ d-d') :
    block P n j a b c d D = block P n j a' b' c' d' D := by
  unfold block
  refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
  split
  next hk => rw [residual_rawValues_congr P n j D ha hb hc hd hk (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  next => rfl

end
end Global366.SymStep
#print axioms Global366.SymStep.rho_congr
#print axioms Global366.SymStep.RowPrecision.symm
#print axioms Global366.SymStep.RowPrecision.row
#print axioms Global366.SymStep.RowPrecision.before
#print axioms Global366.SymStep.RowPrecision.subset
#print axioms Global366.SymStep.RowPrecision.values_eq
#print axioms Global366.SymStep.rawValues_congr
#print axioms Global366.SymStep.rho_rawValues_congr
#print axioms Global366.SymStep.residual_rawValues_congr
#print axioms Global366.SymStep.block_congr
