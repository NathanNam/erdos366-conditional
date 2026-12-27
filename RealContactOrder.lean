import RealContact

/-! All nine reciprocal-band overlaps for any positive real dilation. -/
namespace Global366.RealLocal
open MeasureTheory Finset SymStep Spectral93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def orderProfile (z : ℝ) := (orderAt (1/z) : ℝ)

theorem order_adapted : Adapted orderProfile := by
  constructor
  · have hm : Measurable orderAt := by
      unfold orderAt
      repeat' first | exact measurable_const | apply Measurable.ite (measurableSet_Iic)
    exact (measurable_of_countable (fun x : ℕ => (x:ℝ))).comp
      (hm.comp (measurable_const.div measurable_id))
  · intro z
    unfold orderProfile orderAt
    split_ifs <;> norm_num
  · intro z hz hn
    unfold orderProfile at hn
    have h := (Trace.order_support hz).mp (by exact_mod_cast hn)
    exact ⟨h.1,h.2.trans (by norm_num)⟩

def band (x y t : ℝ) := if x < t ∧ t ≤ y then (1:ℝ) else 0

def kernel (x y z : ℝ) := band x y (1/z) / z^2

theorem kernel_band {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Set.EqOn (kernel x y) ((Set.Ico (1/y) (1/x)).indicator (fun z => 1/z^2)) (Set.Ioi 0) := by
  intro z hz
  change 0 < z at hz
  simp only [kernel,band,lt_one_div hx hz,one_div_le hz hy,Set.indicator,Set.mem_Ico,and_comm]
  split <;> simp_all

theorem kernel_int {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (kernel x y) (Set.Ioi 0) := by
  rw [integrableOn_congr_fun (kernel_band hx hy) measurableSet_Ioi]
  have hc : ContinuousOn (fun z : ℝ => 1/z^2) (Set.Icc (1/y) (1/x)) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ hz => (pow_pos ((one_div_pos.mpr hy).trans_le hz.1) 2).ne')
  exact ((hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).integrable_indicator
    measurableSet_Ico).integrableOn

theorem kernel_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ z in Set.Ioi (0:ℝ), kernel x y z) = max 0 (y-x) := by
  have hsub : Set.Ico (1/y) (1/x) ⊆ Set.Ioi 0 :=
    fun _ hz => (one_div_pos.mpr hy).trans_le hz.1
  rw [setIntegral_congr_fun measurableSet_Ioi (kernel_band hx hy),
    setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hsub]
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonneg.mpr h), integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (one_div_le_one_div_of_le hx h)]
    have he (z : ℝ) : 1 / z^2 = z ^ (-2 : ℤ) := by
      rw [one_div,zpow_neg]
      rfl
    simp_rw [he]
    rw [integral_zpow (Or.inr ⟨by decide,
      Set.notMem_uIcc_of_lt (one_div_pos.mpr hy) (one_div_pos.mpr hx)⟩)]
    norm_num
    ring
  · rw [max_eq_left (sub_nonpos.mpr h), Set.Ico_eq_empty_of_le (one_div_le_one_div_of_le hy h),
      setIntegral_empty]

def leftBound : Fin 3 → ℝ := ![3/15,4/15,12/15]
def rightBound : Fin 3 → ℝ := ![4/15,12/15,15/15]
def multiplicity : Fin 3 → ℝ := ![1,2,1]

theorem band_pos (i : Fin 3) : 0 < leftBound i ∧ 0 < rightBound i := by
  fin_cases i <;> norm_num [leftBound,rightBound]

theorem order_bands (t : ℝ) :
    (orderAt t : ℝ) = ∑ i : Fin 3, multiplicity i * band (leftBound i) (rightBound i) t := by
  norm_num [Fin.sum_univ_three,multiplicity,leftBound,rightBound,band,orderAt]
  split_ifs <;> norm_num <;> grind

theorem band_product {q : ℝ} (hq : 0 < q) (x y a b z : ℝ) :
    band x y (1/z) * band a b (1/(z/q)) / z^2 =
      kernel (max x (a/q)) (min y (b/q)) z := by
  have he : 1 / (z/q) = 1/z * q := by rw [div_div_eq_mul_div,mul_div_right_comm]
  simp only [kernel,band,he,max_lt_iff,le_min_iff,div_lt_iff₀ hq,le_div_iff₀ hq]
  split_ifs <;> first | ring1 | tauto

def bandTerm (q : ℝ) (i j : Fin 3) (z : ℝ) :=
  (multiplicity i * multiplicity j) *
    kernel (max (leftBound i) (leftBound j / q)) (min (rightBound i) (rightBound j / q)) z

theorem bandTerm_bounds {q : ℝ} (hq : 0 < q) (i j : Fin 3) :
    0 < max (leftBound i) (leftBound j / q) ∧ 0 < min (rightBound i) (rightBound j / q) :=
  ⟨lt_max_of_lt_left (band_pos i).1,lt_min (band_pos i).2 (div_pos (band_pos j).2 hq)⟩

theorem bandTerm_int {q : ℝ} (hq : 0 < q) (i j : Fin 3) :
    IntegrableOn (bandTerm q i j) (Set.Ioi 0) :=
  (kernel_int (bandTerm_bounds hq i j).1 (bandTerm_bounds hq i j).2).const_mul _

theorem bandTerm_integral {q : ℝ} (hq : 0 < q) (i j : Fin 3) :
    (∫ z in Set.Ioi (0:ℝ), bandTerm q i j z) =
    (multiplicity i * multiplicity j) *
      overlap q (leftBound i) (rightBound i) (leftBound j) (rightBound j) := by
  unfold bandTerm
  rw [integral_const_mul,kernel_integral (bandTerm_bounds hq i j).1 (bandTerm_bounds hq i j).2]
  rfl

theorem order_pairs {q : ℝ} (hq : 0 < q) (z : ℝ) :
    pair orderProfile q z = ∑ i : Fin 3, ∑ j : Fin 3, bandTerm q i j z := by
  unfold pair orderProfile
  rw [order_bands,order_bands,sum_mul,sum_div]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  rw [bandTerm,← band_product hq]
  ring

theorem dilation_bands (q : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (multiplicity i * multiplicity j) *
      overlap q (leftBound i) (rightBound i) (leftBound j) (rightBound j)) = dilation q := by
  simp [Fin.sum_univ_three,multiplicity,leftBound,rightBound,dilation]
  ring

theorem order_dilation {q : ℝ} (hq : 0 < q) :
    (∫ z in Set.Ioi (0:ℝ), pair orderProfile q z) = dilation q := by
  have hh (i : Fin 3) : IntegrableOn (fun z => ∑ j, bandTerm q i j z) (Set.Ioi 0) :=
    integrable_finsetSum _ (fun j _ => bandTerm_int hq i j)
  simp_rw [order_pairs hq]
  rw [integral_finsetSum univ (fun i _ => hh i),← dilation_bands]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum univ (fun j _ => bandTerm_int hq i j)]
  exact sum_congr rfl (fun j _ => bandTerm_integral hq i j)

theorem order_integrable (p : Nat.Primes) :
    IntegrableOn (fun u => (fontaineData p 8).C (Change.low p u) / u^2)
      (Set.Ico (1:ℝ) p.val) :=
  by
    have h := contact_int p order_adapted
    unfold Change.low levels
    unfold orderProfile at h
    exact h

theorem order_unfold (p : Nat.Primes) :
    Real.log p.val * (∫ u in Set.Ico (1:ℝ) p.val,
      (fontaineData p 8).C (Change.low p u) / u^2) = Cprime p := by
  unfold Change.low levels
  change Real.log p.val * (∫ u in Set.Ico (1:ℝ) p.val,
    (fontaineData p 8).C (fun i => orderProfile ((p.val:ℝ)^i.val*u)) / u^2) = _
  rw [contact_unfold p order_adapted,Cprime]
  apply congrArg (Real.log p.val * ·)
  apply tsum_congr
  intro k
  exact order_dilation (pow_pos (zero_lt_one.trans (Read366.pgt p)) _)

end
end Global366.RealLocal

#print axioms Global366.RealLocal.order_dilation
#print axioms Global366.RealLocal.order_integrable
#print axioms Global366.RealLocal.order_unfold
