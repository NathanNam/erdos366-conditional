import OcticGlobal
import Mathlib.Tactic.ComputeDegree

/- No irreducibility assumption is needed to enumerate the roots. -/
namespace OcticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real Polynomial
noncomputable section
set_option autoImplicit false

def polynomial (z : Qbar) : Qbar[X] :=
  X^4 - C (8*z)*X^3 + C 18*X^2 - C 27

lemma eval_poly (z : Qbar) (x : Qbar) : eval x (polynomial z) = F z x := by
  simp [polynomial,F]

theorem factored_exists (z : Qbar) : ∃ w : Fin 4 → Qbar, Factored z w := by
  have le : (polynomial z).natDegree ≤ 4 := by
    unfold polynomial
    compute_degree
  have coeff : (polynomial z).coeff 4 = 1 := by
    simp only [polynomial,coeff_sub,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]
    norm_num
  have mon := monic_of_natDegree_le_of_coeff_eq_one 4 le coeff
  have deg := natDegree_eq_of_le_of_coeff_ne_zero le (coeff ▸ one_ne_zero)
  have split := IsAlgClosed.splits (polynomial z)
  have num : (polynomial z).roots.card = 4 := split.natDegree_eq_card_roots.symm.trans deg
  obtain ⟨a,A,hA,nA⟩ := Multiset.card_eq_succ_iff.mp num
  obtain ⟨b,B,hB,nB⟩ := Multiset.card_eq_succ_iff.mp nA
  obtain ⟨c,C',hC,nC⟩ := Multiset.card_eq_succ_iff.mp nB
  obtain ⟨d,hD⟩ := Multiset.card_eq_one.mp nC
  refine ⟨![a,b,c,d],?_⟩
  intro x
  rw [← eval_poly,split.eval_eq_prod_roots_of_monic mon,← hA,← hB,← hC,hD,Fin.prod_univ_four]
  simp [mul_assoc]

theorem assembled (g : Global Shape.Local) {B : ℤ} (big : 2^182 ≤ B.natAbs)
    {q cost : ℝ} (hq : 1 < q) {G : Nat.Primes → ℝ} (price : HasPrimeSum G cost)
    (verify : ∀ (X : Qbar) (w v : Fin 4 → Qbar), X^2=(B:Qbar) →
      Factored X w → Factored (-X) v → Scores w v q G) :
    cost ≤ log B.natAbs / 12 + log 8 / 6 + 0.0001 + log 3 / 2 + max 0 (log 24 + budget q) := by
  obtain ⟨X,hx⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (by decide : 0 < 2)
  obtain ⟨w,h⟩ := factored_exists X
  obtain ⟨v,h'⟩ := factored_exists (-X)
  exact bound g h h' hx big hq price (verify X w v hx h h')

end
end OcticGlobal
#print axioms OcticGlobal.factored_exists
#print axioms OcticGlobal.assembled

