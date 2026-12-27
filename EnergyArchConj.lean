import GainPacket

/-! Actual complex conjugation at an embedding of a Galois number field.
Each label g is paired with c g, where φ ∘ c is the conjugate embedding.
At nonreal embeddings this pairing has no fixed points. -/
namespace Global366.SlotEnergy
open NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def labelEmbedding (φ : K →+* ℂ) : (K ≃ₐ[ℚ] K) ≃ (K →+* ℂ) :=
  Equiv.ofBijective (fun g => φ.comp g.toRingHom) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro g h heq
      ext a
      exact φ.injective (RingHom.congr_fun heq a)
    · rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, Embeddings.card])

def conjugator (φ : K →+* ℂ) : K ≃ₐ[ℚ] K :=
  (labelEmbedding φ).symm (ComplexEmbedding.conjugate φ)

theorem conjugator_spec (φ : K →+* ℂ) (a : K) :
    φ (conjugator φ a) = ComplexEmbedding.conjugate φ a :=
  RingHom.congr_fun ((labelEmbedding φ).apply_symm_apply (ComplexEmbedding.conjugate φ)) a

def partner (φ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) : K ≃ₐ[ℚ] K :=
  g.trans (conjugator φ)

theorem partner_spec (φ : K →+* ℂ) (g : K ≃ₐ[ℚ] K) (a : K) :
    φ (partner φ g a) = ComplexEmbedding.conjugate φ (g a) :=
  conjugator_spec φ (g a)

theorem partner_involutive (φ : K →+* ℂ) : Function.Involutive (partner φ) := by
  intro g
  ext a
  apply φ.injective
  rw [partner_spec, ComplexEmbedding.conjugate_coe_eq, partner_spec,
    ComplexEmbedding.conjugate_coe_eq, starRingEnd_self_apply]

theorem partner_ne {φ : K →+* ℂ} (hφ : ¬ ComplexEmbedding.IsReal φ) (g : K ≃ₐ[ℚ] K) :
    partner φ g ≠ g := by
  intro heq
  apply hφ
  rw [ComplexEmbedding.isReal_iff]
  ext a
  obtain ⟨b,rfl⟩ := g.surjective a
  exact (partner_spec φ g b).symm.trans (by rw [heq])

#print axioms conjugator_spec
#print axioms partner_spec
#print axioms partner_involutive
#print axioms partner_ne
end
end Global366.SlotEnergy
