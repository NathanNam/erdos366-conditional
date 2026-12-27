import EnergyContact
import EnergyArch

/-! Both functionals are fixed by the number field and the profile.
The discriminant cancels against the same-shift term of the finite
contact sum. No positivity or comparison theorem is used here. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

def W (N : ℕ) (z : ℕ → ℝ) (q : Profile (Aut K)) :=
  archGrid N z q + fieldDisc K/2 * R2 q +
    B q * R q / (Module.finrank ℚ K : ℝ) - contact q

theorem common_energy (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ) :
    W 191 unitGrid (common K) = Module.finrank ℚ K * Fixed.WQ := by
  have e : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have ha := arch_common (q:=common K) hi common_sample
  rw [W,← show arch (common K) = archGrid 191 unitGrid (common K) from rfl,
    ha,common_R2,common_R,common_B,contact,(contact_sum K).tsum_eq,Fixed.WQ]
  field_simp
  ring

theorem normalized_common (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ) :
    W 191 unitGrid (common K) / (Module.finrank ℚ K : ℝ) = Fixed.WQ := by
  rw [common_energy hi]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Module.finrank_pos.ne')

theorem common_bound (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ) :
    W 191 unitGrid (common K) / (Module.finrank ℚ K : ℝ) ≤ 0.0039725 :=
  (normalized_common hi).trans_le Fixed.source_limit

theorem transfer_concrete {x y : K} {T : Family K} {n : ℕ}
    (Y : System K (Module.finrank ℚ K) n)
    (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ)
    (h : Nonrational x y) (ht : Wdata x y T) (hy : RepresentsFamily Y x y T)
    (hn : 0 < n) (he : Even n) (ε : ℝ) :
    lhs Y ≤ rhs x y T n + ε ↔
    GainLink.charge T ≤ GainLink.allowance x y + factor n / Orders.J n *
      (W 191 unitGrid (common K) / Module.finrank ℚ K) +
      ε / (Module.finrank ℚ K * Orders.J n) := by
  rw [normalized_common hi,transfer_iff Y h ht hy hn he]

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.common_energy
#print axioms Global366.SlotEnergy.normalized_common
#print axioms Global366.SlotEnergy.common_bound
#print axioms Global366.SlotEnergy.transfer_concrete
