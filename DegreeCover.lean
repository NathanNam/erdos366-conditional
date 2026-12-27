import Fibres

/-! The algebraic degree of a normalized mark is bounded independently
of the splitting field and the size of the integer coefficient. -/
namespace Global366
open Read366 Polynomial IntermediateField Module
noncomputable section
set_option autoImplicit false
variable {E : Type} [Field E] [NumberField E] {A : ℤ} {Z u : E}

private theorem simple_bound (t : E) {p : ℚ[X]} {n : ℕ} (hp : p ≠ 0)
    (ht : aeval t p = 0) (hn : p.natDegree ≤ n) :
    finrank ℚ ℚ⟮t⟯ ≤ n := by
  rw [adjoin.finrank (IsIntegral.of_finite ℚ t)]
  exact le_trans (natDegree_le_of_degree_le
    ((minpoly.degree_le_of_ne_zero ℚ t hp ht).trans degree_le_natDegree)) hn

theorem zeta_rank (hz : Z^2+Z+1=0) : finrank ℚ ℚ⟮Z⟯ ≤ 2 := by
  apply simple_bound Z (p := X^2+X+1)
  · intro h
    have e := congrArg (eval (0 : ℚ)) h
    norm_num at e
  · simpa using hz
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact (natDegree_add_le _ _).trans (by simp)
    · simp

theorem cover_rank (hu : FullPoly (A:E) u = 0) : finrank ℚ ℚ⟮u⟯ ≤ 24 := by
  apply simple_bound u (p := (X^6-C 1)*(X^6-C 9)^3-C (64*(A:ℚ))*X^18)
  · intro h
    have e := congrArg (eval (0 : ℚ)) h
    norm_num at e
  · simpa [FullPoly] using hu
  · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans natDegree_mul_le ?_
      rw [natDegree_X_pow_sub_C,natDegree_pow,natDegree_X_pow_sub_C]
    · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem cover_degree (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0) :
    (minpoly ℚ ((Z-Z^2*u)/(1-u))).natDegree ≤ 48 := by
  let K : IntermediateField ℚ E := ℚ⟮Z⟯ ⊔ ℚ⟮u⟯
  have hZ : Z ∈ K := adjoin_simple_le_iff.mp le_sup_left
  have hU : u ∈ K := adjoin_simple_le_iff.mp le_sup_right
  have h : ℚ⟮(Z-Z^2*u)/(1-u)⟯ ≤ K :=
    adjoin_simple_le_iff.mpr (K.div_mem
      (K.sub_mem hZ (K.mul_mem (show Z^2 ∈ K by rw [sq]; exact K.mul_mem hZ hZ) hU)) (K.sub_mem K.one_mem hU))
  rw [← adjoin.finrank (IsIntegral.of_finite ℚ _)]
  exact (finrank_le_of_le_right h).trans ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul (zeta_rank hz) (cover_rank hu)))

end
end Global366
#print axioms Global366.zeta_rank
#print axioms Global366.cover_rank
#print axioms Global366.cover_degree
