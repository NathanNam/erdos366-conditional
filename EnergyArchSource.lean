import EnergyArch

/-! Identification with the A-kernel before the Gamma correction.
For an actual positive-frequency step profile on the chosen partition,
the correction uses its Lebesgue integral R(q²). -/
namespace Global366.SlotEnergy
open NumberField GainLink.Packet MeasureTheory Finset Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {N : ℕ} {z : ℕ → ℝ}

/-- Half-open convention in frequency, with left sample equal to the
value on the whole cell. The profile vanishes outside the partition. -/
structure ArchGridProfile {G : Type} (N : ℕ) (z : ℕ → ℝ) (q : Profile G) : Prop where
  positive : 0 < z 0
  increasing : StrictMonoOn z (Set.Iic N)
  on_cell : ∀ g m, m < N → ∀ t ∈ Set.Ico (z m) (z (m+1)), q g t = q g (z m)
  off_grid : ∀ g t, 0 < t → t ∉ Set.Ico (z 0) (z N) → q g t = 0

def gridSquare (N : ℕ) (z c : ℕ → ℝ) :=
  ∑ m ∈ range N, (c m)^2 * (cellRight z m - cellLeft z m)

private theorem squareCell {a b : ℝ} (ha : 0 < a) (hab : a < b) (r : ℝ) :
    IntegrableOn (fun t : ℝ => r^2 / t^2) (Set.Ico a b) ∧
    (∫ t in Set.Ico a b, r^2 / t^2) = r^2 * (1/a - 1/b) := by
  constructor
  · have hc : ContinuousOn (fun t : ℝ => r^2 / t^2) (Set.Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        (fun _ ht => (pow_pos (ha.trans_le ht.1) 2).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have he (t : ℝ) : r^2 / t^2 = r^2 * t^(-2:ℤ) := by
      rw [div_eq_mul_inv, zpow_neg]
      rfl
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, integral_zpow
      (Or.inr ⟨by decide, Set.notMem_uIcc_of_lt ha (ha.trans hab)⟩)]
    norm_num
    left; ring

variable {q : Profile (K ≃ₐ[ℚ] K)}

omit [IsGalois ℚ K] in
theorem labelSquare_eq (h : ArchGridProfile N z q) (g : K ≃ₐ[ℚ] K) :
    (∫ t in Set.Ioi (0:ℝ), (q g t:ℝ)^2/t^2) = gridSquare N z (gridValues z q g) := by
  let f := fun t => (q g t:ℝ)^2 / t^2
  have h0 : (0:ℕ) ∈ Set.Iic N := Nat.zero_le _
  have hm (m : ℕ) (hm : m < N) : z m < z (m+1) :=
    h.increasing (show m ≤ N from hm.le) (show m+1 ≤ N from hm) (Nat.lt_succ_self m)
  have hd (m : ℕ) (hw : m < N) : IntegrableOn f (Set.Ico (z m) (z (m+1))) ∧
      (∫ t in Set.Ico (z m) (z (m+1)), f t) =
        (gridValues z q g m)^2 * (cellRight z m - cellLeft z m) := by
    have he : Set.EqOn f (fun t => (q g (z m):ℝ)^2 / t^2) (Set.Ico (z m) (z (m+1))) :=
      fun t ht => by simp only [f, h.on_cell g m hw t ht]
    rw [integrableOn_congr_fun he measurableSet_Ico, setIntegral_congr_fun measurableSet_Ico he]
    exact squareCell (h.positive.trans_le (h.increasing.monotoneOn h0 hw.le (Nat.zero_le m)))
      (hm m hw) _
  have hi (m : ℕ) (hw : m < N) : IntervalIntegrable f volume (z m) (z (m+1)) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (hm m hw).le).mpr (hd m hw).1
  have he : (∫ t in Set.Ioi (0:ℝ), f t) = ∫ t in Set.Ico (z 0) (z N), f t := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun _ ht => h.positive.trans_le ht.1
    intro t ht
    simp [f, h.off_grid g t ht.1 ht.2]
  have hz := h.increasing.monotoneOn h0 (Set.mem_Iic.mpr le_rfl) (Nat.zero_le N)
  change (∫ t in Set.Ioi (0:ℝ), f t) = _
  rw [he, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz,
      ← intervalIntegral.sum_integral_adjacent_intervals hi, gridSquare]
  apply sum_congr rfl
  intro m hw
  rw [intervalIntegral.integral_of_le (hm m (mem_range.mp hw)).le,
      ← integral_Ico_eq_integral_Ioc]
  exact (hd m (mem_range.mp hw)).2

def rawDiag (z c : ℕ → ℝ) (m : ℕ) :=
  let a := cellLeft z m
  let b := cellRight z m
  let r := b-a
  (c m)^2 / 2 * ((1 - eulerMascheroniConstant)*r + Spectral93.F b -
    Spectral93.F a - Spectral93.F r)

def rawLabel (N : ℕ) (z c d : ℕ → ℝ) :=
  (∑ m ∈ range N, rawDiag z c m) +
  (∑ l ∈ range N, ∑ m ∈ range l, gridCross z c l m) -
  (∑ l ∈ range N, ∑ m ∈ range N, gridReflect z c d l m)

/-- The unadjusted A-kernel for totally imaginary fields. -/
def sourceA (N : ℕ) (z : ℕ → ℝ) (q : Profile (K ≃ₐ[ℚ] K)) : ℝ :=
  (∑ φ : K →+* ℂ, ∑ g : K ≃ₐ[ℚ] K,
      rawLabel N z (gridValues z q g) (gridValues z q (partner φ g))) /
    (Module.finrank ℚ K : ℝ)

omit [IsGalois ℚ K] in
theorem labelGrid_source (h : ArchGridProfile N z q) (c d : ℕ → ℝ) :
    labelGrid N z c d = rawLabel N z c d - log (2*π*exp 1)/2 * gridSquare N z c := by
  have he : (∑ m ∈ range N, gridDiag z c m) =
      (∑ m ∈ range N, rawDiag z c m) - log (2*π*exp 1)/2 * gridSquare N z c := by
    rw [gridSquare, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    have hw := mem_range.mp hm
    have hp := h.positive.trans_le (h.increasing.monotoneOn (Nat.zero_le _) hw.le (Nat.zero_le m))
    exact gridDiag_gamma z c m hp (h.increasing hw.le (show m+1 ≤ N from hw) (Nat.lt_succ_self m))
  rw [labelGrid, he, rawLabel]
  ring

theorem archGrid_source (hi : ∀ φ : K →+* ℂ, ¬ComplexEmbedding.IsReal φ)
    (h : ArchGridProfile N z q) :
    archGrid N z q = sourceA N z q - log (2*π*exp 1)/2 * R2 q := by
  have he (φ : K →+* ℂ) :
      archEmbedding N z q φ =
        (∑ g : K ≃ₐ[ℚ] K, rawLabel N z (gridValues z q g) (gridValues z q (partner φ g))) -
          log (2*π*exp 1)/2 * R2 q := by
    rw [archEmbedding, R2, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro g _
    rw [ite_eq_right (partner_ne (hi φ) g), labelGrid_source h, labelSquare_eq h]
  unfold archGrid sourceA
  simp_rw [he]
  rw [sum_sub_distrib, sum_const, card_univ, Embeddings.card, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne')]

#print axioms labelSquare_eq
#print axioms labelGrid_source
#print axioms archGrid_source
end
end Global366.SlotEnergy
