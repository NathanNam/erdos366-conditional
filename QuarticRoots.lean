import QuarticGlobal
import Mathlib.Tactic.ComputeDegree

/- No irreducibility assumption is needed to enumerate the roots. -/
namespace QuarticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real Polynomial
noncomputable section
set_option autoImplicit false

def polynomial (z : ℤ) : Qbar[X] :=
  X^4 + C (8*(1-2*(z:Qbar)))*X^3 + C 18*X^2 - C 27

lemma eval_poly (z : ℤ) (x : Qbar) : eval x (polynomial z) = F z x := by
  simp [polynomial,F]

theorem factored_exists (z : ℤ) : ∃ w : Fin 4 → Qbar, Factored z w := by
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

lemma Factored.map_int {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    {K : Type*} [Field K] (σ : Qbar →+* K) (u : ℤ) :
    ∏ i, ((u:K)-σ (w i)) = F z (u:K) := by
  simpa [F,map_ofNat] using congrArg σ (h (u:Qbar))

theorem assembled (g : Global Shape.Local) {z : ℤ} {U T : ℕ} (hu : z.natAbs = U)
    (big : 2^90 ≤ U) {q bonus extra : ℝ} (hq : 1 < q) {E : Nat.Primes → ℝ}
    (price : HasPrimeSum E extra)
    (verify : ∀ w, Factored z w → Scores w q (rates U T bonus E)) :
    0.59795/4 * log U + 0.23479/4 * log T + bonus/4 * log 2 + extra - log 3 ≤
    log U / 6 + log 16 / 6 + 0.0001 + log 3 / 2 + max 0 (log 12 + budget q) := by
  obtain ⟨w,h⟩ := factored_exists z
  exact height g h hu big hq price (verify _ h)

end
end QuarticGlobal
#print axioms QuarticGlobal.factored_exists
#print axioms QuarticGlobal.Factored.map_int
#print axioms QuarticGlobal.assembled
