import ThreeA

/-! Count the unit root in a factorization with multiplicity. -/
namespace Fontaine93.Ternary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Nat.Primes} {X ε t : ℂ_[p]} {m : ℝ} {T : Fin 4 → ℂ_[p]}

theorem oneUnit (hp : p.val=3)
    (hT : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i))
    (h : ∀ i, VExact p.val (T i) 0 ∨ VExact p.val (T i) 1) :
    ∃! i, VExact p.val (T i) 0 := by
  classical
  let d := fun i => VExact p.val (T i) 0
  have hd (i : Fin 4) : VExact p.val (0-T i) (1 - (if d i then 1 else 0)) := by
    rw [zero_sub]
    apply VExact.neg
    by_cases hv : d i
    · rw [ite_eq_left hv,sub_self]
      exact hv
    · rw [ite_eq_right hv,sub_zero]
      exact (h i).resolve_left hv
  have hp0 : VExact p.val (∏ i, (0-T i)) 3 := by
    rw [← hT]
    simpa using (twentySeven hp).neg
  have hc := (exactProd hd Finset.univ).unique hp0
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hc
  have he : ((Finset.univ.filter d).card:ℝ)=1 := by norm_num at hc; linarith
  have hn : (Finset.univ.filter d).card=1 := by exact_mod_cast he
  simpa [d] using Finset.card_eq_one_iff_existsUnique.mp hn

theorem rootAt (hT : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i)) (i : Fin 4) :
    (T i)^4-8*X*(T i)^3+18*(T i)^2-27=0 := by
  rw [hT]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem Branch.casesT {F : Fontaine p} (h : Branch F ε t m) :
    VExact p.val t 0 ∨ VExact p.val t 1 := h.imp And.left And.left

theorem Branch.unit {F : Fontaine p} (h : Branch F ε t m) (ht : VExact p.val t 0) :
    VExact p.val (t-ε) m ∧ VBound p.val (F.D (t-ε)) (m-1) := by
  rcases h with h|h
  · exact h.2
  · exact (zero_ne_one (ht.unique h.1)).elim

theorem Branch.nonunit {F : Fontaine p} (h : Branch F ε t m) (ht : ¬ VExact p.val t 0) :
    VExact p.val t 1 ∧ VBound p.val (F.D t) 0 ∧ VExact p.val (t-1) 0 :=
  Or.resolve_left h fun h => ht h.1

theorem Branch.dt {F : Fontaine p} (h : Branch F ε t m)
    (hm : 3 ≤ m) (he : ε^2=1) : VBound p.val (F.D t) 0 := by
  rcases h with ⟨ht,_,hd⟩|h
  · simpa using shiftD F (ht.bound.sub (unitSign he).bound) (unitSign he).bound
      (hd.mono (by linarith)) (signD F he)
  · exact h.2.1

end
end Fontaine93.Ternary
#print axioms Fontaine93.Ternary.oneUnit
#print axioms Fontaine93.Ternary.Branch.dt
