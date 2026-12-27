import ChangeCombined

/-! Measurable eight-slot profiles and integration of variable real shifts.
The finite partition is by the pair of actual level vectors, so endpoint
conventions at the cut and at jumps of the floor are preserved pointwise. -/
namespace Global366.RealLocal
open MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

abbrev Pattern := (Fin 8 → ℕ) × (Fin 8 → ℕ)

def pattern (p : Nat.Primes) (u : ℝ) : Pattern :=
  (SymStep.levels p u, SymStep.traceLevels p u)

theorem measurable_orderAt : Measurable orderAt := by
  unfold orderAt
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem measurable_carry (U V : ℝ) : Measurable (Trace.carry U V) := by
  have h (a : ℝ) : Measurable (fun u : ℝ => ⌊a*u⌋) :=
    (measurable_const.mul measurable_id).floor
  exact ((h (U+V)).sub (h U)).sub (h V)

theorem measurable_cut (X : ℝ) : Measurable (Trace.cut X) := by
  have h : Measurable Trace.raw :=
    (measurable_carry (1/2) (1/2)).add (measurable_carry (1/3) (1/6))
  unfold Trace.cut
  exact Measurable.ite measurableSet_Ioo h measurable_const

theorem measurable_pattern (p : Nat.Primes) : Measurable (pattern p) := by
  have hm (i : Fin 8) : Measurable (fun u : ℝ => (p.val:ℝ)^i.val*u) :=
    measurable_const.mul measurable_id
  unfold pattern
  refine Measurable.prodMk (Measurable.of_eval ?_) (Measurable.of_eval ?_)
  · intro i
    exact measurable_orderAt.comp ((measurable_const (a := (1:ℝ))).div (hm i))
  · intro i
    exact (measurable_of_countable Int.toNat).comp ((measurable_cut 192).comp (hm i))

theorem finite_range_pattern (p : Nat.Primes) : (range (pattern p)).Finite := by
  let g : ((Fin 8 → Fin 3) × (Fin 8 → Fin 3)) → Pattern :=
    fun z => (fun i => (z.1 i).val, fun i => (z.2 i).val)
  apply (Set.finite_range g).subset
  rintro _ ⟨u, rfl⟩
  exact ⟨(fun i => ⟨SymStep.levels p u i, Nat.lt_succ_iff.mpr (Change.level_bound p u i).1⟩,
          fun i => ⟨SymStep.traceLevels p u i, Nat.lt_succ_iff.mpr (Change.level_bound p u i).2⟩),
         rfl⟩

theorem measurable_pattern_fiber (p : Nat.Primes) (z : Pattern) :
    MeasurableSet (pattern p ⁻¹' {z}) :=
  (measurable_pattern p) (measurableSet_singleton z)

theorem eval_by_pattern (p : Nat.Primes) (f : Pattern → ℝ → ℝ) :
    (fun u => f (pattern p u) u) = (fun u =>
      ∑ z ∈ (finite_range_pattern p).toFinset, (pattern p ⁻¹' {z}).indicator (f z) u) := by
  funext u
  have hm := (finite_range_pattern p).mem_toFinset.mpr (Set.mem_range_self u)
  rw [Finset.sum_eq_single_of_mem (pattern p u) hm]
  · exact (Set.indicator_of_mem (show u ∈ pattern p ⁻¹' {pattern p u} from rfl) _).symm
  · intro z _ hz
    exact Set.indicator_of_notMem (show u ∉ pattern p ⁻¹' {z} from Ne.symm hz) _

/-- Only the patterns actually attained by this prime require integrable branches. -/
theorem integrableOn_by_pattern (p : Nat.Primes) {s : Set ℝ} {μ : Measure ℝ}
    (f : Pattern → ℝ → ℝ)
    (hf : ∀ z ∈ range (pattern p), IntegrableOn (f z) s μ) :
    IntegrableOn (fun u => f (pattern p u) u) s μ := by
  rw [eval_by_pattern p f]
  refine integrable_finsetSum _ (f := fun z => (pattern p ⁻¹' {z}).indicator (f z)) ?_
  intro z hz
  exact (hf z ((finite_range_pattern p).mem_toFinset.mp hz)).indicator
    (measurable_pattern_fiber p z)

/-- The integral breaks up exactly over the measurable level sets. -/
theorem integral_by_pattern (p : Nat.Primes) {s : Set ℝ} {μ : Measure ℝ}
    (f : Pattern → ℝ → ℝ)
    (hf : ∀ z ∈ range (pattern p), IntegrableOn (f z) s μ) :
    (∫ u in s, f (pattern p u) u ∂μ) =
      ∑ z ∈ (finite_range_pattern p).toFinset, ∫ u in s ∩ (pattern p ⁻¹' {z}), f z u ∂μ := by
  rw [eval_by_pattern p f, integral_finsetSum _
    (f := fun z => (pattern p ⁻¹' {z}).indicator (f z))]
  · refine Finset.sum_congr rfl ?_
    intro z _
    exact setIntegral_indicator (measurable_pattern_fiber p z)
  · intro z hz
    exact (hf z ((finite_range_pattern p).mem_toFinset.mp hz)).indicator
      (measurable_pattern_fiber p z)

/-- A positive lower endpoint suffices, independently of prime and interval length. -/
theorem integrable_pattern_Icc (p : Nat.Primes) {a b : ℝ} (ha : 0 < a)
    (f : Pattern → ℝ → ℝ) (hf : ∀ z ∈ range (pattern p), ContinuousOn (f z) (Icc a b)) :
    IntegrableOn (fun u => f (pattern p u) u / u^2) (Icc a b) := by
  refine integrableOn_by_pattern p (fun z u => f z u / u^2) ?_
  intro z hz
  have hc : ContinuousOn (fun u => f z u / u^2) (Icc a b) :=
    (hf z hz).div (continuous_id.pow 2).continuousOn
      (fun _ hu => pow_ne_zero _ (ha.trans_le hu.1).ne')
  exact hc.integrableOn_Icc

theorem integrable_pattern (p : Nat.Primes) (f : Pattern → ℝ → ℝ)
    (hf : ∀ a, Continuous (f a)) :
    IntegrableOn (fun u => f (pattern p u) u / u^2) (Ico (1:ℝ) p.val) := by
  exact (integrable_pattern_Icc p zero_lt_one f (b := p.val)
    (fun z _ => (hf z).continuousOn)).mono_set Ico_subset_Icc_self

#print axioms measurable_orderAt
#print axioms measurable_carry
#print axioms measurable_cut
#print axioms measurable_pattern
#print axioms finite_range_pattern
#print axioms measurable_pattern_fiber
#print axioms eval_by_pattern
#print axioms integrableOn_by_pattern
#print axioms integral_by_pattern
#print axioms integrable_pattern_Icc
#print axioms integrable_pattern
end
end Global366.RealLocal
