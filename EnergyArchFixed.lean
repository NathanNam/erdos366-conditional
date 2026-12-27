import EnergyArchSource
import EnergyContact
import OAI.NumberTheory.Beal.Spectral

/-! Two exact specializations. The cutoff trace and the mark have
different frequency grids. The scalar mark uses the negative reflection
in AΓ. The upper bound Asource elsewhere has the opposite sign. -/
namespace Global366.SlotEnergy
open NumberField GainLink.Packet Real OAI.NumberTheory.Beal
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The upstream one-band fee is exactly the adjusted diagonal for
one visit on the reciprocal band, at arbitrary positive endpoints. -/
theorem theta_diagonal (b : Band) :
    Spectral.theta b * b.width = diagonalSource (1/b.hi) (1/b.lo) 1 := by
  have hq := (sub_pos.mpr ((one_lt_div b.pos).mpr b.lt)).ne'
  have hr : 1 / b.lo / (1 / b.hi) = b.hi / b.lo := by
    rw [one_div, one_div, div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
  have he : Spectral93.entropy (b.hi/b.lo) =
      (b.hi/b.lo)/(b.hi/b.lo-1) * log (b.hi/b.lo) - log (b.hi/b.lo-1) := by
    rw [Spectral93.entropy, sub_div, mul_div_cancel_left₀ _ hq]
    ring
  unfold Spectral.theta Band.width diagonalSource
  rw [hr, he, log_mul (by positivity : (2:ℝ)*π ≠ 0) (exp_pos 1).ne', log_exp]
  ring

variable (K : Type) [Field K] [NumberField K]

theorem common_arch_profile : ArchGridProfile 191 unitGrid (common K) := by
  constructor
  · norm_num [unitGrid]
  · intro m _ l _ hml
    simpa [unitGrid] using hml
  · intro g m hm t ht
    have hx : t ∈ Set.Ico ((m+1:ℕ):ℝ) (((m+1:ℕ):ℝ)+1) := by
      simpa [unitGrid, Nat.cast_succ] using ht
    exact_mod_cast (common_cell g m hm hx).trans (common_sample g m hm).symm
  · intro g t _ ht
    have hn : t ∉ Set.Ico (1:ℝ) 192 := by simpa [unitGrid] using ht
    exact_mod_cast (common_cast g t).trans (trace_zero hn)

def markGrid (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 then 5/4 else if m = 2 then 15/4 else 5

def markValues (m : ℕ) : ℝ := if m = 1 then 2 else 1

theorem markGrid_increasing : StrictMonoOn markGrid (Set.Iic 3) := by
  intro m hm l hl hml
  rw [Set.mem_Iic] at hm hl
  interval_cases m <;> interval_cases l <;> norm_num [markGrid] at hml ⊢

theorem mark_sample (g : K ≃ₐ[ℚ] K) (m : ℕ) (hm : m < 3) :
    (mark K g (markGrid m):ℝ) = markValues m := by
  interval_cases m <;> norm_num [mark, orderAt, markGrid, markValues]

theorem mark_arch_profile : ArchGridProfile 3 markGrid (mark K) := by
  refine ⟨by norm_num [markGrid], markGrid_increasing, ?_, ?_⟩
  · intro g m hm t ht
    have hp : 0 < markGrid m := by interval_cases m <;> norm_num [markGrid]
    have hlo := one_div_lt_one_div_of_lt (hp.trans_le ht.1) ht.2
    have hhi := one_div_le_one_div_of_le hp ht.1
    interval_cases m <;> norm_num [mark,markGrid,orderAt] at hlo hhi ⊢ <;>
      split_ifs <;> first | rfl | linarith
  · intro g t ht hn
    by_contra hz
    exact hn ((Trace.order_support ht).mp hz)

theorem markGrid_eq : realGrid 3 markGrid markValues = Csource - Dsource := by
  norm_num [realGrid, gridDiag, gridReflect, gridCross, cellLeft, cellRight,
    Finset.sum_range_succ, markGrid, markValues, Csource, Dsource]
  ring

variable {K} [IsGalois ℚ K]

theorem archGrid_mark (hi : ∀ φ : K →+* ℂ, ¬ComplexEmbedding.IsReal φ) :
    archGrid 3 markGrid (mark K) = Module.finrank ℚ K * (Csource - Dsource) := by
  rw [← markGrid_eq]
  exact archGrid_common hi (mark_sample K)

theorem sourceA_common (hi : ∀ φ : K →+* ℂ, ¬ComplexEmbedding.IsReal φ) :
    sourceA 191 unitGrid (common K) - log (2*π*exp 1)/2 * R2 (common K) =
      Module.finrank ℚ K * Fixed.intervalA := by
  rw [← archGrid_source hi (common_arch_profile K)]
  exact arch_common hi common_sample

#print axioms theta_diagonal
#print axioms common_arch_profile
#print axioms markGrid_increasing
#print axioms mark_sample
#print axioms mark_arch_profile
#print axioms markGrid_eq
#print axioms archGrid_mark
#print axioms sourceA_common
end
end Global366.SlotEnergy
