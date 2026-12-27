import RealVisit

/-! One schedule for a fixed profile simultaneously realizes all rational
shifts and all their representatives. Neither the construction of the list
nor its row counts use a choice of rational shift. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Matrix Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {F : Fontaine p}
variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ}
variable (X : Model F s Q d)

structure ShiftData (F : Fontaine p) where
  q : ℚ
  U : F.A
  hU : RationalShift F q U

def familyRows (n : ℕ) (z : ShiftData F) := modelRows X z.hU n

theorem first_schedule (n : ℕ) (a : Fin 8 → ℕ) (L : List (Fin 8)) :
    Path (familyRows X n) (target n a 0) (target n (fun i => a i + L.count i) 0)
      (fun z => originalBlocks (points F 8) (fontaineData p 8) (denominators F X.V z.U) n
        (shifted F X.T z.U) a L) := by
  induction L generalizing a with
  | nil => simpa [originalBlocks] using! Path.empty (familyRows X n) (target n a 0)
  | cons i L ih =>
    let f := fun b l (z : ShiftData F) => (fontaineData p 8).discount i *
      sInf (originalValues (points F 8) (denominators F X.V z.U) n (shifted F X.T z.U) a i b l)
    have e := block_path (familyRows X n) a i f
      (by intro b l h; funext z; rw [familyRows, first_values X z.hU a i b l h]; rfl) n le_rfl
    rw [block_done] at e
    have h := e.trans (ih (Chart.bump a i))
    have hh : (fun j => Chart.bump a i j + L.count j) = fun j => a j + (i::L).count j := by
      funext j
      by_cases hj : j = i <;> simp [Chart.bump,hj,Ne.symm]
      omega
    rw [hh] at h
    convert h using 1
    funext z
    simp only [originalBlocks,Pi.add_apply,Finset.sum_apply,ite_apply,Pi.zero_apply,
      mul_sum,mul_ite,mul_zero,f]

theorem tail_schedule (n : ℕ) (a k : Fin 8 → ℕ) (L : List (Fin 8)) :
    Path (familyRows X n) (target n a k) (target n a (fun i => k i + L.count i))
      (fun z => originalTail (points F 8) (fontaineData p 8) (denominators F X.V z.U) n
        (shifted F X.T z.U) a k L) := by
  induction L generalizing k with
  | nil => simpa [originalTail] using! Path.empty (familyRows X n) (target n a k)
  | cons i L ih =>
    let f := fun (l : Fin (n+1)) (z : ShiftData F) => (fontaineData p 8).discount i *
      sInf (originalTailValues (points F 8) (denominators F X.V z.U) n (shifted F X.T z.U) a k i l)
    have e := tail_path (familyRows X n) a i k f
      (by intro l; funext z; rw [familyRows, tail_values X z.hU a k i l]; rfl)
    have h := e.trans (ih (TailChart.bump k i))
    have hh : (fun j => TailChart.bump k i j + L.count j) = fun j => k j + (i::L).count j := by
      funext j
      by_cases hj : j = i <;> simp [TailChart.bump,hj,Ne.symm]
      omega
    rw [hh] at h
    convert h using 1
    funext z
    simp only [originalTail,Pi.add_apply,Finset.sum_apply,mul_sum,f]

theorem realized_path (n : ℕ) {l : Fin 8 × Fin (n+1) → ℕ} {x : ShiftData F → ℝ}
    (h : Path (familyRows X n) 0 l x) :
    ∃ L : List (Fin 8 × Fin (n+1)), (∀ i, L.count i = l i) ∧
      ∀ {q : ℚ} {U : F.A} (hU : RationalShift F q U),
        (modelRows X hU n).cost 0 L = x ⟨q,U,hU⟩ := by
  obtain ⟨L,hL,hc⟩ := h.realize
  refine ⟨L,fun i => ?_,fun {q U} hU => hc ⟨q,U,hU⟩⟩
  rw [← hL i]
  clear hL hc
  induction L with
  | nil => rfl
  | cons y L ih => simp only [List.count_cons,beq_iff_eq,ih]

theorem uniform_base (u : ℝ) :
    ∃ L : List (Fin 8 × Fin (1+1)), (∀ i, L.count i = baseOrders p u i) ∧
      ∀ {q : ℚ} {U : F.A} (hU : RationalShift F q U), (modelRows X hU 1).cost 0 L = X.baseCost U u := by
  have h := first_schedule X 1 0 (L192 p u)
  have h0 : target 1 0 0 = 0 := by funext r; simp [target]
  have ha : (fun i => (0:Fin 8 → ℕ) i + (L192 p u).count i) = levels p u := by
    funext i
    simp [L192,visits_count]
  rw [h0,ha] at h
  exact realized_path X 1 h

theorem uniform_power (n : ℕ) (u : ℝ) :
    ∃ L : List (Fin 8 × Fin (n+1)), (∀ i, L.count i = profile p u n i) ∧
      ∀ {q : ℚ} {U : F.A} (hU : RationalShift F q U), (modelRows X hU n).cost 0 L = X.total U n u := by
  have e := first_schedule X n 0 (L192 p u)
  have f := tail_schedule X n (levels p u) 0 (M192 p u n)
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
  exact realized_path X n (e.trans f)

end
end Global366.RealLocal
#print axioms Global366.RealLocal.first_schedule
#print axioms Global366.RealLocal.tail_schedule
#print axioms Global366.RealLocal.realized_path
#print axioms Global366.RealLocal.uniform_base
#print axioms Global366.RealLocal.uniform_power
