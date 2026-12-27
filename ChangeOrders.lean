import ChangeMonomials
/-! Orders and the sum of squares for the profile cut at 192. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open Polynomial Orders
def profile (p : Nat.Primes) (u : ℝ) (n : ℕ) (r : Fin 8 × Fin (n+1)) :=
  Orders.order n (levels p u r.1) (traceLevels p u r.1) r.2.val

theorem level_bound (p : Nat.Primes) (u : ℝ) (i : Fin 8) :
    levels p u i ≤ 2 ∧ traceLevels p u i ≤ 2 := by
  constructor
  · unfold levels orderAt
    split_ifs <;> decide
  · unfold traceLevels
    have := Trace.cut_bounds 192 ((p.val:ℝ)^i.val*u)
    omega

theorem depth (p : Nat.Primes) {u : ℝ} (hu : 1 ≤ u) {n : ℕ} (he : Even n)
    (r : Fin 8 × Fin (n+1)) : profile p u n r ≤ 3*n := by
  let a := levels p u r.1
  let t := traceLevels p u r.1
  have h0 : a ≤ 2*t := envelope p hu _
  have h1 : (a:ℝ) ≤ 2 := by exact_mod_cast (level_bound p u r.1).1
  have h2 : (t:ℝ) ≤ 2 := by exact_mod_cast (level_bound p u r.1).2
  have h3 : (r.2.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp r.2.isLt
  have h : (Orders.order n a t r.2.val:ℝ) ≤ 3*n := by
    rw [Orders.order_cast he h0,Orders.q]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) a),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast h

def squares (p : Nat.Primes) (u : ℝ) (n : ℕ) :=
  ∑ i : Fin 8, (1/(p.val:ℝ)^i.val) *
    ((n+1:ℝ)*((n:ℝ)*traceLevels p u i)^2 + J n*(levels p u i:ℝ)^2/2)

variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ} {U : F.A}
theorem model_squares (X : Model F s Q d) (hU : RationalShift F q U)
    {n : ℕ} (he : Even n) {u : ℝ} (hu : 1 ≤ u) :
    (modelRows X hU n).squareSum (profile p u n) = squares p u n := by
  rw [Rows.squareSum,Fintype.sum_prod_type,squares]
  apply sum_congr rfl
  intro i _
  change (∑ r : Fin (n+1), 1/(p.val:ℝ)^i.val *
    (Orders.order n (levels p u i) (traceLevels p u i) r.val:ℝ)^2) = _
  rw [← mul_sum]
  simp_rw [Orders.order_cast he (envelope p hu i)]
  rw [Fin.sum_univ_eq_sum_range (fun j => (Orders.q n (levels p u i) (traceLevels p u i) j)^2),
    order_squares]

def ordered (p : Nat.Primes) (u : ℝ) (n : ℕ) :=
  (univ : Finset (Fin 8 × Fin (n+1))).toList.flatMap
    (fun i => List.replicate (profile p u n i) i)

theorem ordered_count (p : Nat.Primes) (u : ℝ) (n : ℕ) (i : Fin 8 × Fin (n+1)) :
    (ordered p u n).count i = profile p u n i := by
  rw [ordered,List.count_flatMap,← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp only [Finset.toList_toFinset,Function.comp_apply,List.count_replicate,beq_iff_eq]
  simp

end
end Global366.Change

#print axioms Global366.Change.depth
#print axioms Global366.Change.model_squares
#print axioms Global366.Change.ordered_count
