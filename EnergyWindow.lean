import EnergyWindowFinite

/-! Integrability of arbitrary finite shifted contact windows.
The finite set of Boolean cell memberships keeps the endpoint convention
of ArchGridProfile, including for a lower endpoint less than one. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
  {M N : ℕ} {z : ℕ → ℝ} {q : Profile (Aut K)} {lo : ℝ}


namespace Window
abbrev Mask (N : ℕ) := Fin N → Bool

def locate (N : ℕ) (z : ℕ → ℝ) (t : ℝ) : Mask N :=
  fun i => if t ∈ Set.Ico (z i.val) (z (i.val+1)) then true else false

theorem measurable_locate (N : ℕ) (z : ℕ → ℝ) : Measurable (locate N z) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem located {t : ℝ} (ht : t ∈ Set.Ico (z 0) (z N)) :
    ∃ i, locate N z t i = true := by
  suffices aux : ∀ n ≤ N, t < z n → ∃ i, locate N z t i = true from aux N le_rfl ht.2
  intro n
  induction n with
  | zero => exact fun _ h => (ht.1.not_gt h).elim
  | succ n ih =>
    intro hn h
    by_cases h' : t < z n
    · exact ih (by omega) h'
    · exact ⟨⟨n,hn⟩,ite_eq_left (show t ∈ Set.Ico (z n) (z (n+1)) from
        ⟨le_of_not_gt h',h⟩)⟩

variable {G : Type}

def sample (z : ℕ → ℝ) (q : Profile G) (g : G) (w : Mask N) : ℝ :=
  if h : ∃ i, w i = true then (q g (z h.choose.val) : ℝ) else 0

theorem sample_locate {q : Profile G} (h : ArchGridProfile N z q) (g : G)
    {t : ℝ} (ht : 0 < t) :
    sample z q g (locate N z t) = (q g t:ℝ) := by
  unfold sample
  split
  · next hw =>
    have hx : t ∈ Set.Ico (z hw.choose.val) (z (hw.choose.val+1)) := by
      simpa [locate] using hw.choose_spec
    rw [h.on_cell g _ hw.choose.isLt t hx]
  · next hw =>
    rw [h.off_grid g t ht (fun hx => hw (located hx)),Nat.cast_zero]

def shiftedMask (N M : ℕ) (z : ℕ → ℝ) (p : Nat.Primes) (u : ℝ) : Fin M → Mask N :=
  fun i => locate N z ((p.val:ℝ)^i.val * u)

theorem measurable_mask (N M : ℕ) (z : ℕ → ℝ) (p : Nat.Primes) :
    Measurable (shiftedMask N M z p) :=
  Measurable.of_eval fun _ => (measurable_locate N z).comp (measurable_const.mul measurable_id)

theorem finite_integrable {ι : Type} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {c : ℝ → ι} (hc : Measurable c) (f : ι → ℝ)
    (hp : 0 < lo) (b : ℝ) (n : ℕ) :
    IntegrableOn (fun u => f (c u)/u^n) (Set.Ico lo b) := by
  have hm : Measurable (fun u => f (c u)/u^n) :=
    ((measurable_of_countable f).comp hc).div (measurable_id.pow_const n)
  apply IntegrableOn.of_bound measure_Ico_lt_top hm.aestronglyMeasurable ((∑ i, ‖f i‖)/lo^n)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  rw [norm_div,Real.norm_of_nonneg (pow_nonneg (hp.le.trans hu.1) _)]
  exact div_le_div₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (single_le_sum (f:=fun i => ‖f i‖) (fun _ _ => norm_nonneg _) (mem_univ (c u)))
    (pow_pos hp _) (pow_le_pow_left₀ hp.le hu.1 _)

end Window

theorem full_integrable (h : ArchGridProfile N z q) (hp : 0 < lo) (M : ℕ)
    (v : PPlace K p.val) :
    IntegrableOn (fun u => fullFn M v q u / u^2) (Set.Ico lo (p.val * lo)) := by
  let F (m : Fin M → Window.Mask N) := fullTotal v (fun i g => Window.sample z q g (m i))
  refine (Window.finite_integrable (Window.measurable_mask N M z p) F hp _ 2).congr_fun
    ?_ measurableSet_Ico
  intro u hu
  have hu' := hp.trans_le hu.1
  have hp' := zero_lt_one.trans (Read366.pgt p)
  have he (i : Fin M) (g : Aut K) : Window.sample z q g (Window.shiftedMask N M z p u i) =
      (q g ((p.val:ℝ)^i.val * u):ℝ) := Window.sample_locate h g (by positivity)
  simp only [F,he,fullFn]

theorem full_hasSum (h : ArchGridProfile N z q) (hp : 0 < lo) (M : ℕ) :
    HasSum (fullContactPrime lo M q) (fullContact lo M q) :=
  (full_summable h hp M).hasSum

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Window.measurable_locate
#print axioms Global366.SlotEnergy.Window.located
#print axioms Global366.SlotEnergy.Window.sample_locate
#print axioms Global366.SlotEnergy.Window.measurable_mask
#print axioms Global366.SlotEnergy.Window.finite_integrable
#print axioms Global366.SlotEnergy.full_integrable
#print axioms Global366.SlotEnergy.full_hasSum
