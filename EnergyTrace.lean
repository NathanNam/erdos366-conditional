import GainPacket

/-! The fixed two-carry trace as a common profile on all automorphism
slots. These identities compute its logarithmic, linear, and square
integrals from the actual half-open cells at cutoff 192. -/
namespace Global366.SlotEnergy
open GainLink GainLink.Packet RealLocal MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def common (K : Type) [Field K] [NumberField K] : Profile (K ≃ₐ[ℚ] K) :=
  fun _ u => (Trace.cut 192 u).toNat

variable {K : Type} [Field K] [NumberField K]

theorem common_cast (g : K ≃ₐ[ℚ] K) (u : ℝ) :
    (common K g u : ℝ) = traceProfile u := by
  rw [common,traceProfile,← Int.cast_natCast,Int.toNat_of_nonneg (Trace.cut_bounds _ _).1]

theorem common_cell (g : K ≃ₐ[ℚ] K) (m : ℕ) (hm : m < 191) {u : ℝ}
    (hu : u ∈ Set.Ico ((m+1:ℕ):ℝ) (((m+1:ℕ):ℝ)+1)) :
    (common K g u : ℝ) = Fixed.value m := by
  rw [common_cast,traceProfile,Fixed.cut_cell (m+1) u (by omega) (by omega) hu.1 hu.2,
    Int.cast_natCast,Fixed.value]

theorem common_sample (g : K ≃ₐ[ℚ] K) (m : ℕ) (hm : m < 191) :
    (common K g ((m+1:ℕ):ℝ) : ℝ) = Fixed.value m :=
  common_cell g m hm ⟨le_rfl,lt_add_one _⟩

theorem trace_zero {u : ℝ} (hu : u ∉ Set.Ico (1:ℝ) 192) : traceProfile u = 0 := by
  have h : Trace.cut 192 u = 0 := by
    by_contra hn
    exact hu (Trace.cut_support hn)
  rw [traceProfile,h,Int.cast_zero]

/-- Extension by zero from the 191 cells. -/
theorem trace_extend {f : ℝ → ℝ}
    (hz : ∀ u, traceProfile u = 0 → f u = 0)
    (hf : IntegrableOn f (Set.Ico (1:ℝ) 192)) :
    IntegrableOn f (Set.Ioi (0:ℝ)) ∧
      (∫ u in Set.Ioi (0:ℝ), f u) = ∫ u in Set.Ico (1:ℝ) 192, f u := by
  constructor
  · have he : (Set.Ico (1:ℝ) 192).indicator f = f := by
      funext u
      by_cases hu : u ∈ Set.Ico (1:ℝ) 192
      · exact Set.indicator_of_mem hu f
      · exact (Set.indicator_of_notMem hu f).trans (hz u (trace_zero hu)).symm
    have hi := hf.integrable_indicator measurableSet_Ico
    rw [he] at hi
    exact hi.integrableOn
  · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro u hu
      exact zero_lt_one.trans_le hu.1
    · intro u hu
      exact hz u (trace_zero hu.2)

theorem trace_B_cell (j : ℕ) (hj : 1 ≤ j) (hu : j < 192) :
    IntegrableOn (fun u => traceProfile u / u) (Set.Ico (j:ℝ) (j+1)) ∧
    (∫ u in Set.Ico (j:ℝ) (j+1), traceProfile u / u) =
      (PrimeTrace.d j:ℝ) * (Real.log ((j:ℝ)+1) - Real.log j) := by
  have he : Set.EqOn (fun u => traceProfile u/u)
      (fun u => (PrimeTrace.d j:ℝ)/u) (Set.Ico (j:ℝ) (j+1)) := by
    intro u h
    simp only [traceProfile,Fixed.cut_cell j u hj hu h.1 h.2,Int.cast_natCast]
  rw [integrableOn_congr_fun he measurableSet_Ico,setIntegral_congr_fun measurableSet_Ico he]
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hp' : 0 < (j:ℝ)+1 := by positivity
  constructor
  · have hc : ContinuousOn (fun u => (PrimeTrace.d j:ℝ)/u) (Set.Icc (j:ℝ) (j+1)) :=
      continuousOn_const.div continuousOn_id (fun _ hz => (hp.trans_le hz.1).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  · rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 1))]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hp hp',Real.log_div hp'.ne' hp.ne']

theorem trace_B :
    IntegrableOn (fun u => traceProfile u/u) (Set.Ioi (0:ℝ)) ∧
    (∫ u in Set.Ioi (0:ℝ), traceProfile u/u) = Fixed.intervalB := by
  have hf : IntegrableOn (fun u => traceProfile u/u) (Set.Ico (1:ℝ) 192) := by
    apply IntegrableOn.of_bound measure_Ico_lt_top
      (trace_adapted.meas.div measurable_id).aestronglyMeasurable 2
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    change ‖traceProfile u / u‖ ≤ 2
    rw [norm_div,Real.norm_of_nonneg (zero_le_one.trans hu.1)]
    exact (div_le_self (norm_nonneg _) hu.1).trans (trace_adapted.bd u)
  have he := trace_extend (fun u h => by rw [h,zero_div]) hf
  refine ⟨he.1,he.2.trans ?_⟩
  rw [Fixed.cutoff_sum _ (fun j hj hu => (trace_B_cell j hj hu).1),
    Fixed.intervalB_eq,Fixed.cellB,Fixed.cellSum]
  apply sum_congr rfl
  intro m hm
  have hm' := mem_range.mp hm
  rw [(trace_B_cell (m+1) (by omega) (by omega)).2,Fixed.value,
    show ((m+1:ℕ):ℝ)+1 = ((m+2:ℕ):ℝ) from (Nat.cast_succ (m+1)).symm]
  ring

theorem trace_R :
    IntegrableOn (fun u => traceProfile u/u^2) (Set.Ioi (0:ℝ)) ∧
    (∫ u in Set.Ioi (0:ℝ), traceProfile u/u^2) = Fixed.intervalR := by
  have he := trace_extend (fun u h => by rw [h,zero_div]) traceIntegrable
  exact ⟨he.1,he.2.trans traceIntegral⟩

theorem trace_R2 :
    IntegrableOn (fun u => (traceProfile u)^2/u^2) (Set.Ioi (0:ℝ)) ∧
    (∫ u in Set.Ioi (0:ℝ), (traceProfile u)^2/u^2) = Fixed.S := by
  have he := trace_extend (fun u h => by rw [pair,h,zero_mul,zero_div])
    (pair_int trace_adapted 1 le_rfl 192)
  have hpair : pair traceProfile 1 = fun u => (traceProfile u)^2/u^2 := by
    funext u
    rw [pair,div_one,pow_two (traceProfile u)]
  rw [← hpair]
  exact ⟨he.1,he.2.trans trace_square_integral⟩

theorem common_finite (K : Type) [Field K] [NumberField K] : FiniteMass (common K) := by
  intro g
  simp_rw [common_cast]
  exact trace_R2.1

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem common_B : B (common K) = Module.finrank ℚ K * Fixed.intervalB := by
  unfold B
  simp_rw [common_cast,trace_B.2]
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]

theorem common_R : R (common K) = Module.finrank ℚ K * Fixed.intervalR := by
  unfold R
  simp_rw [common_cast,trace_R.2]
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]

theorem common_R2 : R2 (common K) = Module.finrank ℚ K * Fixed.S := by
  unfold R2
  simp_rw [common_cast,trace_R2.2]
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]

end
end Global366.SlotEnergy

#print axioms Global366.SlotEnergy.common_cast
#print axioms Global366.SlotEnergy.common_cell
#print axioms Global366.SlotEnergy.common_sample
#print axioms Global366.SlotEnergy.trace_zero
#print axioms Global366.SlotEnergy.trace_extend
#print axioms Global366.SlotEnergy.trace_B_cell
#print axioms Global366.SlotEnergy.trace_B
#print axioms Global366.SlotEnergy.trace_R
#print axioms Global366.SlotEnergy.trace_R2
#print axioms Global366.SlotEnergy.common_finite
#print axioms Global366.SlotEnergy.common_B
#print axioms Global366.SlotEnergy.common_R
#print axioms Global366.SlotEnergy.common_R2
#check Global366.SlotEnergy.common_sample
#check Global366.SlotEnergy.common_finite
#check Global366.SlotEnergy.common_B
#check Global366.SlotEnergy.common_R
#check Global366.SlotEnergy.common_R2
