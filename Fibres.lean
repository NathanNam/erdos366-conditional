import FontaineFamily93

/-! Factorization of the degree-24 polynomial. The indexing preserves
    multiplicities, including for any zero roots. -/
namespace Read366
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def FullPoly {K : Type*} [Field K] (a z : K) :=
  (z^6-1)*(z^6-9)^3-64*a*z^18

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem splitCube (t : K) : ∃ u : Fin 3 → K,
    (∀ k, (u k)^3 = t) ∧ ∀ z, z^3-t = ∏ k, (z-u k) := by
  have hm := monic_X_pow_sub_C t (n := 3) (by decide)
  have hs := IsAlgClosed.splits (Polynomial.X^3 - C t)
  obtain ⟨u,hu⟩ := Fontaine93.indexProd _
    (hs.natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C)
  have h (z : K) : z^3-t = ∏ k, (z-u k) := by
    rw [← hu, ← hs.eval_eq_prod_roots_of_monic hm]
    simp
  refine ⟨u, fun k => sub_eq_zero.mp ?_, h⟩
  rw [h]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)

theorem cubes (a X : K) (T S : Fin 4 → K) (hX : X^2 = a+1)
    (hT : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i))
    (hS : ∀ z, z^4-8*(-X)*z^3+18*z^2-27=∏ i, (z-S i)) :
    ∃ U V : Fin 4 → Fin 3 → K, (∀ i k, (U i k)^3=T i) ∧
      (∀ i k, (V i k)^3=S i) ∧ ∀ z, FullPoly a z =
        (∏ i, ∏ k, (z-U i k)) * (∏ i, ∏ k, (z-V i k)) := by
  choose U hU hu using fun i => splitCube (T i)
  choose V hV hv using fun i => splitCube (S i)
  refine ⟨U,V,hU,hV,fun z => ?_⟩
  simp_rw [← hu,← hv]
  rw [← hT,← hS,FullPoly]
  linear_combination 64*z^18*hX

end
end Read366
#print axioms Read366.splitCube
#print axioms Read366.cubes
