import ChangeVisit
import ChangeFirst
import ChangeSecond

/-! The ordered base-ring cost in W9 can realize the full two-phase
symmetric calculation of W10, on the very same initial columns. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open Polynomial
variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d n : ℕ} {q : ℚ} {U : F.A}
variable (X : Model F s Q d) (hU : RationalShift F q U)
theorem first_schedule (n : ℕ) (a : Fin 8 → ℕ) (L : List (Fin 8)) :
    (modelRows X hU n).Path (target n a 0) (target n (fun i => a i + L.count i) 0)
      (originalBlocks (points F 8) (fontaineData p 8) (denominators F X.V U) n
        (shifted F X.T U) a L) := by
  induction L generalizing a with
  | nil => simpa [originalBlocks] using Rows.Path.empty (modelRows X hU n) (target n a 0)
  | cons i L ih =>
    let f := fun b l => (fontaineData p 8).discount i *
      sInf (originalValues (points F 8) (denominators F X.V U) n (shifted F X.T U) a i b l)
    have e := block_path (modelRows X hU n) a i f
      (by intro b l h; rw [first_values X hU a i b l h]; rfl) n le_rfl
    rw [block_done] at e
    have h := e.trans (ih (Chart.bump a i))
    have hh : (fun j => Chart.bump a i j + L.count j) = fun j => a j + (i::L).count j := by
      funext j
      by_cases hj : j = i <;> simp [Chart.bump,hj,Ne.symm]
      omega
    rw [hh] at h
    rw [originalBlocks]
    simp only [mul_sum,mul_ite,mul_zero]
    exact h

theorem tail_schedule (n : ℕ) (a k : Fin 8 → ℕ) (L : List (Fin 8)) :
    (modelRows X hU n).Path (target n a k) (target n a (fun i => k i + L.count i))
      (originalTail (points F 8) (fontaineData p 8) (denominators F X.V U) n
        (shifted F X.T U) a k L) := by
  induction L generalizing k with
  | nil => simpa [originalTail] using Rows.Path.empty (modelRows X hU n) (target n a k)
  | cons i L ih =>
    let f := fun l : Fin (n+1) => (fontaineData p 8).discount i *
      sInf (originalTailValues (points F 8) (denominators F X.V U) n (shifted F X.T U) a k i l)
    have e := tail_path (modelRows X hU n) a i k f
      (by intro l; rw [tail_values X hU a k i l]; rfl)
    have h := e.trans (ih (TailChart.bump k i))
    have hh : (fun j => TailChart.bump k i j + L.count j) = fun j => k j + (i::L).count j := by
      funext j
      by_cases hj : j = i <;> simp [TailChart.bump,hj,Ne.symm]
      omega
    rw [hh] at h
    rw [originalTail,mul_sum]
    exact h

theorem realized_path (n : ℕ) {l : Fin 8 × Fin (n+1) → ℕ} {x : ℝ}
    (h : (modelRows X hU n).Path 0 l x) :
    ∃ L : List (Fin 8 × Fin (n+1)), (∀ i, L.count i = l i) ∧ (modelRows X hU n).cost 0 L = x := by
  obtain ⟨L,hL,hc⟩ := h.realize
  refine ⟨L,fun i => ?_,hc⟩
  rw [← hL i]
  clear hL hc
  induction L with
  | nil => rfl
  | cons y L ih => simp only [List.count_cons,beq_iff_eq,ih]

theorem same_schedule (n : ℕ) (u : ℝ) :
    ∃ L : List (Fin 8 × Fin (n+1)), (∀ r, L.count r = profile p u n r) ∧
      (modelRows X hU n).cost 0 L = X.total U n u := by
  have e := first_schedule X hU n 0 (L192 p u)
  have f := tail_schedule X hU n (levels p u) 0 (M192 p u n)
  have h0 : target n 0 0 = 0 := by funext r; simp [target]
  have ha : (fun i => (0:Fin 8 → ℕ) i + (L192 p u).count i) = levels p u := by
    funext i
    simp [L192,visits_count]
  have hb : target n (levels p u) (fun i => (0:Fin 8 → ℕ) i + (M192 p u n).count i) =
      profile p u n := by
    funext r
    simp [target,M192,visits_count,profile,Orders.order,add_comm,mul_comm]
  rw [h0,ha] at e
  rw [hb] at f
  exact realized_path X hU n (e.trans f)

end
end Global366.Change

#print axioms Global366.Change.first_schedule
#print axioms Global366.Change.tail_schedule
#print axioms Global366.Change.same_schedule
