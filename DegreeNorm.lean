import DegreeLower
import DegreeFifteen

/-! Compute the exact geometric mean of the reciprocal, using the
constant term 729 of the irreducible octic in the cube. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Finset Real Polynomial IntermediateField Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {E : Type} [Field E] [NumberField E] {A : ℤ} {u : E}

theorem octic_minpoly (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0) :
    minpoly ℚ (u^3) = (Orbit93.P (-A-1)).map (Int.castRingHom ℚ) := by
  have he : aeval (u^3) ((Orbit93.P (-A-1)).map (Int.castRingHom ℚ)) = 0 := by
    simp [Orbit93.P,map_ofNat]
    unfold FullPoly at hu
    linear_combination hu
  exact (minpoly.eq_of_irreducible_of_monic (Orbit93.irreducible_Q _ (by linarith)) he
    ((Orbit93.monic_P _).map _)).symm

theorem octic_tower (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0) :
    finrank ℚ E = 8 * finrank ℚ⟮u^3⟯ E := by
  rw [← finrank_mul_finrank ℚ ℚ⟮u^3⟯ E,adjoin.finrank (IsIntegral.of_finite ℚ _),
    octic_minpoly hA hu,(Orbit93.monic_P _).natDegree_map _,Orbit93.degree_P]

theorem octic_product (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0) :
    (∏ τ : E →ₐ[ℚ] ℂ, τ (u^3)) = (729:ℂ)^finrank ℚ⟮u^3⟯ E := by
  rw [← Algebra.norm_eq_prod_embeddings,
    Algebra.norm_eq_prod_roots ℂ (IsAlgClosed.splits _)]
  congr 1
  rw [octic_minpoly hA hu,aroots_def]
  have hp := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic
    (((Orbit93.monic_P (-A-1)).map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ))
  rw [coeff_map,coeff_map,Orbit93.coeff_zero_P,
    ((Orbit93.monic_P _).map _).natDegree_map _,(Orbit93.monic_P _).natDegree_map _,
    Orbit93.degree_P] at hp
  norm_num at hp
  exact hp.symm

theorem reciprocal_average (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u = 0) :
    (∑ τ : E →ₐ[ℚ] ℂ, log ‖τ (3/u^3)‖) / (finrank ℚ E : ℝ) = log 3/4 := by
  have hp : (∏ τ : E →ₐ[ℚ] ℂ, ‖τ (3/u^3)‖) = (3:ℝ)^(2 * finrank ℚ⟮u^3⟯ E) := by
    rw [← norm_prod]
    simp only [map_div₀,map_ofNat,prod_div_distrib,prod_const,card_univ,AlgHom.card,
      octic_product hA hu,norm_div,norm_pow]
    rw [octic_tower hA hu,pow_mul,pow_mul]
    rw [← div_pow]
    norm_num
  have hn (τ : E →ₐ[ℚ] ℂ) (_ : τ ∈ univ) : ‖τ (3/u^3)‖ ≠ 0 :=
    (prod_ne_zero_iff.mp (show (∏ τ : E →ₐ[ℚ] ℂ, ‖τ (3/u^3)‖) ≠ 0 by rw [hp]; positivity))
      τ (mem_univ τ)
  have hl := congrArg log hp
  rw [log_prod hn,log_pow] at hl
  rw [div_eq_iff (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=E)).ne'),hl,octic_tower hA hu]
  push_cast
  ring

end
end Global366
#print axioms Global366.octic_minpoly
#print axioms Global366.octic_tower
#print axioms Global366.octic_product
#print axioms Global366.reciprocal_average
