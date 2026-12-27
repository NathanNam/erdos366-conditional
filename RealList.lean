import RealSandwich
/-! Uniform estimates for any fixed list, including all repeated visits. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}


abbrev Schedule (n : ℕ) := List (Fin 8 × Fin (n+1))

variable (X : Model F s Q d) (hU : RationalShift F q U) (hV : RationalShift F t V)

theorem minimum {k : Fin 8 × Fin (n+1) → ℕ} (hk : ((modelRows X hU n).ker k).FG)
    (i : Fin 8 × Fin (n+1)) :
    IsLeast ((modelRows X hU n).values k i) (sInf ((modelRows X hU n).values k i)) := by
  obtain ⟨_,_,hm,_⟩ := (modelRows X hU n).image (model_independent X hU n) hk i
  rw [hm.csInf_eq]
  exact hm

theorem walk_bound (k : Fin 8 × Fin (n+1) → ℕ)
    (hu : ((modelRows X hU n).ker k).FG) (hv : ((modelRows X hV n).ker k).FG)
    (L : Schedule n) :
    |(modelRows X hU n).cost k L - (modelRows X hV n).cost k L| ≤
      (L.length:ℝ)*n/2*|(q:ℝ)-t| := by
  induction L generalizing k with
  | nil => simp [Rows.cost]
  | cons i L ih =>
    have hs := discounted_sandwich X hU hV n k i (minimum X hU hu i) (minimum X hV hv i)
    have ht := ih _ ((modelRows X hU n).fg_next hu i) ((modelRows X hV n).fg_next hv i)
    rw [Rows.cost,Rows.cost,add_sub_add_comm]
    refine (abs_add_le ..).trans ((add_le_add hs ht).trans ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

theorem cost_bound (L : Schedule n) :
    |(modelRows X hU n).cost 0 L - (modelRows X hV n).cost 0 L| ≤
      (L.length:ℝ)*n/2*|(q:ℝ)-t| :=
  walk_bound X hU hV 0 (by rw [Rows.ker_zero]; exact Module.Finite.fg_top)
    (by rw [Rows.ker_zero]; exact Module.Finite.fg_top) L

theorem same_bracket {V : F.A} (hv : RationalShift F q V) (L : Schedule n) :
    (modelRows X hU n).cost 0 L = (modelRows X hv n).cost 0 L := by
  simpa [sub_eq_zero] using cost_bound X hU hv L

end
end Global366.RealLocal

#print axioms Global366.RealLocal.cost_bound
#print axioms Global366.RealLocal.same_bracket
