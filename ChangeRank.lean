import ChangeSchedule
/-! The unnormalized rank-two row requested by W10. In degree one,
the first phase reads only this row. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open NumberField Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {σ : Fin e ≃ Fontaine.Branch p K}
variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ} {U : F.A}
variable (R : Constants K σ s Q) (X : Model F s Q d) (hU : RationalShift F q U)

def mass (p : Nat.Primes) (f : Fin 8 → ℝ) : ℝ :=
  ∑ i, 1/(p.val:ℝ)^i.val * f i ^ 2

def low (p : Nat.Primes) (u : ℝ) (i : Fin 8) := (levels p u i : ℝ)
def high (p : Nat.Primes) (u : ℝ) (n : ℕ) (i : Fin 8) := (n:ℝ)*traceLevels p u i

def baseOrders (p : Nat.Primes) (u : ℝ) := target 1 (levels p u) 0

theorem base_depth (p : Nat.Primes) (u : ℝ) (r : Fin 8 × Fin 2) : baseOrders p u r ≤ 2 := by
  unfold baseOrders target
  have ha := (level_bound p u r.1).1
  have hi : r.2.val ≤ 1 := Nat.lt_succ_iff.mp r.2.isLt
  simpa using Nat.mul_le_mul hi ha

theorem base_sq (u : ℝ) :
    (modelRows X hU 1).squareSum (baseOrders p u) = mass p (low p u) := by
  rw [Rows.squareSum,Fintype.sum_prod_type,mass]
  apply sum_congr rfl
  intro i _
  change (∑ j : Fin 2, 1/(p.val:ℝ)^i.val * ((j.val * levels p u i + 0:ℕ):ℝ)^2) = _
  simp [Fin.sum_univ_two,low]

theorem square_mass (p : Nat.Primes) (u : ℝ) (n : ℕ) :
    squares p u n = (n+1:ℝ)*mass p (high p u n) + Orders.J n/2 * mass p (low p u) := by
  rw [squares,mass,mass,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold low high
  ring

theorem base_schedule (u : ℝ) :
    ∃ L : List (Fin 8 × Fin (1+1)), (∀ r, L.count r = baseOrders p u r) ∧
      (modelRows X hU 1).cost 0 L = X.baseCost U u := by
  have h := first_schedule X hU 1 0 (L192 p u)
  have h0 : target 1 0 0 = 0 := by funext r; simp [target]
  have ha : (fun i => (0:Fin 8 → ℕ) i + (L192 p u).count i) = levels p u := by
    funext i
    simp [L192,visits_count]
  rw [h0,ha] at h
  exact realized_path X hU 1 h

theorem base_comparison (hd : 2 ≤ d) (u : ℝ) (L : List (Fin 8 × Fin (1+1)))
    (hl : ∀ r, L.count r = baseOrders p u r) :
    (R.extRows X hU 1).Attained 0 L ∧ (R.extRows X hU 1).Split (baseOrders p u) ∧
    (R.extRows X hU 1).cost 0 L = (e:ℝ)*(modelRows X hU 1).cost 0 L +
      ord p (discr K : ℂ_[p])/2 * mass p (low p u) := by
  have h := modelExtension_finite (numberFrame F K σ) X hU 1 (R.Y F) (R.D F)
    (R.den_ne F) (R.agrees X) (baseOrders p u) (fun r => (base_depth p u r).trans hd) L hl
  rw [base_sq X hU u] at h
  exact h

end
end Global366.Change

#print axioms Global366.Change.base_comparison
#print axioms Global366.Change.base_schedule
