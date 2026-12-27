import Absolute

/-! Transport of complete root lists. Polynomial identities descend through
an embedding and then extend along another. Matching the fibres of the
root lists retains all multiplicities, with no separability assumption. -/
namespace Global366
open Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

theorem eval_factorization {K : Type} [Field K] [Infinite K] (P : ℤ[X]) (T : ι → K)
    (hT : ∀ z : K, Read366.evalInt z P = ∏ i, (z-T i)) :
    P.map (algebraMap ℤ K) = ∏ i, (X-C (T i)) := by
  apply Polynomial.funext
  intro z
  rw [eval_map_algebraMap,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  exact hT z

theorem root_list {K : Type} [Field K] (T : ι → K) :
    (∏ i, (X-C (T i))).roots = Finset.univ.val.map T := by
  have h := roots_multiset_prod_X_sub_C (Finset.univ.val.map T)
  rw [Multiset.map_map] at h
  exact h

theorem root_permutation {K : Type} [Field K] (V T : ι → K)
    (h : (∏ i, (X-C (V i))) = ∏ i, (X-C (T i))) :
    ∃ π : Equiv.Perm ι, ∀ i, V i = T (π i) := by
  classical
  have hr := congrArg Polynomial.roots h
  rw [root_list,root_list] at hr
  have hc (x : K) : Fintype.card {i // V i=x} = Fintype.card {i // T i=x} := by
    have m := congrArg (Multiset.count x) hr
    rw [Multiset.count_map,Multiset.count_map] at m
    rw [Fintype.card_subtype,Fintype.card_subtype,Finset.card_def,Finset.card_def,
      Finset.filter_val,Finset.filter_val]
    simpa only [eq_comm] using m
  let a (x : K) : {i // V i=x} ≃ {i // T i=x} := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv a,fun i => (Equiv.ofFiberEquiv_map a i).symm⟩

variable {E K : Type} [Field E] [Algebra ℚ E] [Field K] [Algebra ℚ K]

/-- Transport the factorization to a new embedding using only the integral
coefficients and the original complex factorization. -/
theorem map_factorization (e : E →ₐ[ℚ] ℂ) (f : E →ₐ[ℚ] K)
    (P : ℤ[X]) (U : ι → E)
    (hR : ∀ z : ℂ, Read366.evalInt z P = ∏ i, (z-e (U i))) :
    P.map (algebraMap ℤ K) = ∏ i, (X-C (f (U i))) := by
  have hE : P.map (algebraMap ℤ E) = ∏ i, (X-C (U i)) := by
    apply Polynomial.map_injective e.toRingHom e.injective
    rw [Polynomial.map_map,RingHom.ext_int (e.toRingHom.comp (algebraMap ℤ E)) (algebraMap ℤ ℂ),Polynomial.map_prod]
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact eval_factorization P (fun i => e (U i)) hR
  have hK := congrArg (Polynomial.map f.toRingHom) hE
  rw [Polynomial.map_map,RingHom.ext_int (f.toRingHom.comp (algebraMap ℤ E)) (algebraMap ℤ K),Polynomial.map_prod] at hK
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] at hK
  exact hK

variable [CharZero K]

/-- The same index set can be used at every place after a permutation.
Repeated roots get separate indices. -/
theorem transfer (e : E →ₐ[ℚ] ℂ) (f : E →ₐ[ℚ] K) (P : ℤ[X]) (U : ι → E)
    (hR : ∀ z : ℂ, Read366.evalInt z P = ∏ i, (z-e (U i)))
    (T : ι → K) (hT : ∀ z : K, Read366.evalInt z P = ∏ i, (z-T i)) :
    ∃ π : Equiv.Perm ι, ∀ i, f (U i) = T (π i) :=
  root_permutation (fun i => f (U i)) T
    ((map_factorization e f P U hR).symm.trans (eval_factorization P T hT))

end
end Global366
#print axioms Global366.root_permutation
#print axioms Global366.map_factorization
#print axioms Global366.transfer
