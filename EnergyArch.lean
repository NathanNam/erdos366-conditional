import EnergyArchGrid

/-! Archimedean energy on a common finite frequency partition with
independent multiplicities at every Galois label. The intended partition
is strictly increasing and positive. The values sampled at left endpoints
describe the corresponding step profile, with zero values off the grid.
No assertion of equality to arbitrary between-sample data is used. -/
namespace Global366.SlotEnergy
open NumberField Finset GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def gridValues (z : ℕ → ℝ) (q : Profile (K ≃ₐ[ℚ] K)) (g : K ≃ₐ[ℚ] K) :=
  fun m : ℕ => (q g (z m) : ℝ)

/-- Per-embedding form. In the totally imaginary case every ordered
conjugate pair has two distinct labels. -/
def archEmbedding (N : ℕ) (z : ℕ → ℝ) (q : Profile (K ≃ₐ[ℚ] K)) (φ : K →+* ℂ) :=
  ∑ g : K ≃ₐ[ℚ] K, labelGrid N z (gridValues z q g)
    (if partner φ g = g then (fun _ => 0) else gridValues z q (partner φ g))

/-- AΓ with the diagonal correction applied on each reciprocal cell. -/
def archGrid (N : ℕ) (z : ℕ → ℝ) (q : Profile (K ≃ₐ[ℚ] K)) : ℝ :=
  (∑ φ : K →+* ℂ, archEmbedding N z q φ) / (Module.finrank ℚ K : ℝ)

theorem archEmbedding_common {φ : K →+* ℂ} (hi : ¬ComplexEmbedding.IsReal φ)
    {N : ℕ} {z c : ℕ → ℝ} {q : Profile (K ≃ₐ[ℚ] K)}
    (h : ∀ g m, m < N → (q g (z m) : ℝ) = c m) :
    archEmbedding N z q φ = Module.finrank ℚ K * realGrid N z c := by
  have hlabel (g : K ≃ₐ[ℚ] K) :
      labelGrid N z (gridValues z q g)
        (if partner φ g = g then (fun _ => 0) else gridValues z q (partner φ g)) =
      realGrid N z c := by
    rw [ite_eq_right (partner_ne hi g), ← labelGrid_common]
    exact labelGrid_congr (h g) (h (partner φ g))
  unfold archEmbedding
  simp_rw [hlabel]
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul]

theorem archGrid_common (hi : ∀ φ : K →+* ℂ, ¬ComplexEmbedding.IsReal φ)
    {N : ℕ} {z c : ℕ → ℝ} {q : Profile (K ≃ₐ[ℚ] K)}
    (h : ∀ g m, m < N → (q g (z m) : ℝ) = c m) :
    archGrid N z q = Module.finrank ℚ K * realGrid N z c := by
  unfold archGrid
  simp_rw [fun φ => archEmbedding_common (hi φ) h]
  rw [sum_const, card_univ, Embeddings.card, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne')

def unitGrid (m : ℕ) := ((m+1 : ℕ) : ℝ)

def arch (q : Profile (K ≃ₐ[ℚ] K)) : ℝ := archGrid 191 unitGrid q

theorem realGrid_fixed : realGrid 191 unitGrid Fixed.value = Fixed.intervalA := by
  rfl

theorem arch_common (hi : ∀ φ : K →+* ℂ, ¬ComplexEmbedding.IsReal φ)
    {q : Profile (K ≃ₐ[ℚ] K)}
    (h : ∀ g m, m < 191 → (q g (↑(m+1 : ℕ)) : ℝ) = Fixed.value m) :
    arch q = Module.finrank ℚ K * Fixed.intervalA := by
  rw [arch, ← realGrid_fixed]
  exact archGrid_common hi h

#print axioms archEmbedding_common
#print axioms archGrid_common
#print axioms realGrid_fixed
#print axioms arch_common
end
end Global366.SlotEnergy
