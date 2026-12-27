import ChangeCombined
import SourceContact

/-! Unfold a discounted contact into its ordinary integer dilations. -/
namespace Global366.RealLocal
open MeasureTheory Finset SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Profiles supported on [1,192) in the positive half-line. -/
structure Adapted (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bd : ∀ z : ℝ, ‖f z‖ ≤ 2
  supp : ∀ z : ℝ, 0 < z → f z ≠ 0 → 1 ≤ z ∧ z < 192

def pair (f : ℝ → ℝ) (q z : ℝ) := f z * f (z/q) / z^2

theorem triangle (D : PivotMean.Data (Fin 8)) (a : Fin 8 → ℝ) :
    D.C a = ∑ i, ∑ j, if j.val < i.val then D.contact i j * a j * a i else 0 := by
  let w (i j : Fin 8) := if j.val < i.val then D.contact i j * a j * a i else 0
  have hw (i j : Fin 8) : D.contact i j * a j * a i = w i j + w j i := by
    rcases lt_trichotomy j.val i.val with h|h|h
    · simp only [w,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),add_zero]
    · have e : j = i := Fin.ext h
      subst j
      simp [w,D.contact_diag]
    · simp only [w, ite_eq_right (not_lt.mpr h.le), ite_eq_left h, zero_add]
      rw [D.contact_symm]
      ring
  change D.C a = ∑ i, ∑ j, w i j
  rw [D.double_sum]
  simp_rw [hw,sum_add_distrib]
  rw [show (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j from sum_comm]
  exact add_self_div_two _

theorem triangle_nat (p : Nat.Primes) (a : ℕ → ℝ) :
    (fontaineData p 8).C (fun i => a i.val) =
      ∑ j ∈ range 8, ∑ i ∈ range j, (1 / (p.val:ℝ)^j) * a i * a j := by
  rw [triangle, ← Fin.sum_univ_eq_sum_range
    (fun j => ∑ i ∈ range j, (1 / (p.val:ℝ)^j) * a i * a j) 8]
  apply sum_congr rfl
  intro j _
  let w (i : ℕ) := if i < j.val then 1 / (p.val:ℝ)^j.val * a i * a j.val else 0
  calc
    _ = ∑ i : Fin 8, w i.val := by
      apply sum_congr rfl
      intro i _
      by_cases h : i.val < j.val
      · have hne : j ≠ i := by intro e; subst i; exact lt_irrefl _ h
        have hm := one_div_le_one_div_of_le
          (pow_pos (zero_lt_one.trans (Read366.pgt p)) i.val)
          (pow_le_pow_right₀ (Read366.pgt p).le h.le)
        simp only [w, ite_eq_left h, fontaine_discount p hne, min_eq_left hm]
      · simp only [w, ite_eq_right h]
    _ = ∑ i ∈ range 8, w i := Fin.sum_univ_eq_sum_range w 8
    _ = ∑ i ∈ range j.val, w i := by
      symm
      apply sum_subset (range_mono j.isLt.le)
      intro i _ hi
      exact ite_eq_right (mt mem_range.mpr hi)
    _ = _ := sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))

variable {f : ℝ → ℝ}

theorem contact_pointwise (p : Nat.Primes) (hf : Adapted f) {u : ℝ}
    (hu : u ∈ Set.Ico (1:ℝ) p.val) :
    (fontaineData p 8).C (fun i => f ((p.val:ℝ)^i.val * u)) / u^2 =
    ∑ k ∈ range 8, ∑ j ∈ range 8,
      (p.val:ℝ)^j * pair f ((p.val:ℝ)^(k+1)) ((p.val:ℝ)^j * u) := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  have hu' := zero_lt_one.trans_le hu.1
  rw [triangle_nat p (fun i => f ((p.val:ℝ)^i * u)), sum_div, sum_comm (s := range 8)
    (t := range 8)]
  apply sum_congr rfl
  intro j hj
  rw [sum_div, ← sum_range_reflect]
  calc
    _ = ∑ k ∈ range j, (p.val:ℝ)^j * pair f ((p.val:ℝ)^(k+1)) ((p.val:ℝ)^j * u) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      have he : (p.val:ℝ)^j * u / (p.val:ℝ)^(k+1) = (p.val:ℝ)^(j-1-k) * u := by
        rw [div_eq_iff (pow_pos hp _).ne',mul_right_comm,← pow_add,
          show j-1-k+(k+1)=j by omega]
      rw [pair,he]
      field_simp
    _ = _ := by
      apply sum_subset (range_mono (mem_range.mp hj).le)
      intro k _ hk
      have h : j ≤ k := le_of_not_gt (mt mem_range.mpr hk)
      have hlt : (p.val:ℝ)^j * u / (p.val:ℝ)^(k+1) < 1 := by
        rw [div_lt_one (pow_pos hp _)]
        calc
          _ < (p.val:ℝ)^j * p.val := mul_lt_mul_of_pos_left hu.2 (pow_pos hp _)
          _ = (p.val:ℝ)^(j+1) := (pow_succ _ _).symm
          _ ≤ _ := pow_le_pow_right₀ (Read366.pgt p).le (Nat.succ_le_succ h)
      have hz : f ((p.val:ℝ)^j * u / (p.val:ℝ)^(k+1)) = 0 := by
        by_contra hn
        exact not_le.mpr hlt (hf.supp _ (by positivity) hn).1
      simp [pair,hz]

theorem pair_bound (hf : Adapted f) (q : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    ‖pair f q z‖ ≤ 4 := by
  rw [pair,norm_div,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (div_le_self (by positivity) (one_le_pow₀ hz)).trans
    ((mul_le_mul (hf.bd _) (hf.bd _) (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem pair_meas (hf : Adapted f) (q : ℝ) : Measurable (pair f q) :=
  (hf.meas.mul (hf.meas.comp (measurable_id.div_const q))).div (measurable_id.pow_const 2)

theorem pair_int (hf : Adapted f) (q : ℝ) {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    IntegrableOn (pair f q) (Set.Ico a b) := by
  apply IntegrableOn.of_bound measure_Ico_lt_top (pair_meas hf q).aestronglyMeasurable 4
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  exact pair_bound hf _ (ha.trans hu.1)

theorem pair_scaled_int (hf : Adapted f) (q : ℝ) {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    IntegrableOn (fun u => a * pair f q (a*u)) (Set.Ico (1:ℝ) b) := by
  apply Integrable.const_mul
  apply IntegrableOn.of_bound measure_Ico_lt_top
    ((pair_meas hf q).comp (measurable_const.mul measurable_id)).aestronglyMeasurable 4
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  exact pair_bound hf _ (one_le_mul_of_one_le_of_one_le ha hu.1)

theorem pair_scale (p : Nat.Primes) (q : ℝ) (j : ℕ) :
    (∫ u in Set.Ico (1:ℝ) p.val, (p.val:ℝ)^j * pair f q ((p.val:ℝ)^j*u)) =
    ∫ z in (p.val:ℝ)^j..(p.val:ℝ)^(j+1), pair f q z := by
  have hp := pow_pos (zero_lt_one.trans (Read366.pgt p)) j
  rw [integral_const_mul,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (Read366.pgt p).le,
    intervalIntegral.integral_comp_mul_left (pair f q) hp.ne',mul_one,← pow_succ,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem cutoff_power (p : Nat.Primes) : (192:ℝ) ≤ (p.val:ℝ)^8 := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  exact le_trans (by norm_num : (192:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) hp _)

theorem pair_sum (p : Nat.Primes) (hf : Adapted f) (q : ℝ) :
    (∑ j ∈ range 8, ∫ u in Set.Ico (1:ℝ) p.val,
      (p.val:ℝ)^j * pair f q ((p.val:ℝ)^j*u)) =
    ∫ z in Set.Ioi (0:ℝ), pair f q z := by
  have hint (j : ℕ) (_ : j < 8) :
      IntervalIntegrable (pair f q) volume ((p.val:ℝ)^j) ((p.val:ℝ)^(j+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le
      (pow_le_pow_right₀ (Read366.pgt p).le (by omega))]
    exact pair_int hf q (one_le_pow₀ (Read366.pgt p).le) _
  simp_rw [pair_scale]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j => (p.val:ℝ)^j) hint,
    pow_zero,intervalIntegral.integral_of_le (one_le_pow₀ (Read366.pgt p).le),
    ← integral_Ico_eq_integral_Ioc]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro z hz
    exact zero_lt_one.trans_le hz.1
  · intro z hz
    have h : f z = 0 := by
      by_contra hn
      have hs := hf.supp z hz.1 hn
      exact hz.2 ⟨hs.1,hs.2.trans_le (cutoff_power p)⟩
    simp [pair,h]

theorem pair_tail (p : Nat.Primes) (hf : Adapted f) (k : ℕ) (hk : k ∉ range 8) :
    (∫ z in Set.Ioi (0:ℝ), pair f ((p.val:ℝ)^(k+1)) z) = 0 := by
  have hk' : 8 ≤ k := le_of_not_gt (mt mem_range.mpr hk)
  have hq := (cutoff_power p).trans (pow_le_pow_right₀ (Read366.pgt p).le
    (show 8 ≤ k+1 by omega))
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  by_cases h : f z = 0
  · simp [pair,h]
  have hq' : 0 < (p.val:ℝ)^(k+1) := by linarith
  have h' : f (z/(p.val:ℝ)^(k+1)) = 0 := by
    by_contra hn
    have hs := (hf.supp _ (div_pos hz hq') hn).1
    exact ((hf.supp _ hz h).2.trans_le hq).not_ge ((one_le_div hq').mp hs)
  simp [pair,h']

theorem contact_int (p : Nat.Primes) (hf : Adapted f) :
    IntegrableOn (fun u => (fontaineData p 8).C (fun i => f ((p.val:ℝ)^i.val * u)) / u^2)
      (Set.Ico (1:ℝ) p.val) := by
  rw [integrableOn_congr_fun (fun _ hu => contact_pointwise p hf hu) measurableSet_Ico]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    pair_scaled_int hf _ (one_le_pow₀ (Read366.pgt p).le) _

theorem contact_unfold (p : Nat.Primes) (hf : Adapted f) :
    (∫ u in Set.Ico (1:ℝ) p.val,
      (fontaineData p 8).C (fun i => f ((p.val:ℝ)^i.val * u)) / u^2) =
    ∑' k : ℕ, ∫ z in Set.Ioi (0:ℝ), pair f ((p.val:ℝ)^(k+1)) z := by
  let g (k j : ℕ) (u : ℝ) := (p.val:ℝ)^j * pair f ((p.val:ℝ)^(k+1)) ((p.val:ℝ)^j*u)
  have hg (k j : ℕ) : IntegrableOn (g k j) (Set.Ico (1:ℝ) p.val) :=
    pair_scaled_int hf _ (one_le_pow₀ (Read366.pgt p).le) _
  have hh (k : ℕ) : IntegrableOn (fun u => ∑ j ∈ range 8, g k j u) (Set.Ico (1:ℝ) p.val) :=
    integrable_finsetSum _ (fun j _ => hg k j)
  rw [setIntegral_congr_fun measurableSet_Ico (fun _ hu => contact_pointwise p hf hu),
    (hasSum_sum_of_ne_finset_zero (pair_tail p hf)).tsum_eq,
    integral_finsetSum (range 8) (fun k _ => hh k)]
  apply sum_congr rfl
  intro k _
  rw [integral_finsetSum (range 8) (fun j _ => hg k j)]
  exact pair_sum p hf _

def traceProfile (u : ℝ) := (Trace.cut 192 u : ℝ)

theorem trace_adapted : Adapted traceProfile := by
  constructor
  · have hm : Measurable (Trace.cut 192) := by
      have hc : Measurable Trace.raw := by
        unfold Trace.raw Trace.first Trace.second Trace.carry
        fun_prop
      exact hc.ite (measurableSet_Ioo (a := (0:ℝ)) (b := 192)) measurable_const
    exact (measurable_of_countable (fun x : ℤ => (x:ℝ))).comp hm
  · intro u
    have h : (0:ℝ) ≤ traceProfile u := by
      unfold traceProfile
      exact_mod_cast (Trace.cut_bounds 192 u).1
    rw [Real.norm_of_nonneg h]
    unfold traceProfile
    exact_mod_cast (Trace.cut_bounds 192 u).2
  · intro u _ h
    unfold traceProfile at h
    exact Trace.cut_support (X := 192) (u := u) (by exact_mod_cast h)

theorem trace_real (p : Nat.Primes) (u : ℝ) (i : Fin 8) :
    (traceLevels p u i : ℝ) = traceProfile ((p.val:ℝ)^i.val*u) := by
  unfold traceLevels traceProfile
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Trace.cut_bounds _ _).1]

theorem trace_integrable (p : Nat.Primes) :
    IntegrableOn (fun u => (fontaineData p 8).C (fun i => (traceLevels p u i:ℝ)) / u^2)
      (Set.Ico (1:ℝ) p.val) := by
  simp_rw [trace_real]
  exact contact_int p trace_adapted

theorem trace_unfold (p : Nat.Primes) :
    Real.log p.val * (∫ u in Set.Ico (1:ℝ) p.val,
      (fontaineData p 8).C (fun i => (traceLevels p u i:ℝ)) / u^2) = Fixed.localContact p := by
  simp_rw [trace_real]
  rw [contact_unfold p trace_adapted,Fixed.localContact]
  simp only [pair,traceProfile,Fixed.dilate,Fixed.integrand,Nat.cast_pow]

end
end Global366.RealLocal
#print axioms Global366.RealLocal.contact_unfold
#print axioms Global366.RealLocal.trace_integrable
#print axioms Global366.RealLocal.trace_unfold
