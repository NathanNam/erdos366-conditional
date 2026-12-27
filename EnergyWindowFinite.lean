import EnergyWindowCore

/-! Every omitted forward or backward shift outside the finite band
has zero level. For sufficiently large primes only the initial shift
can contribute, and its entire contact vanishes away from the discriminant. -/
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


omit [IsGalois ℚ K] in
theorem full_forward_zero (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) (p : Nat.Primes) {u : ℝ} (hu : lo ≤ u)
    (i : ℕ) (hi : M ≤ i) (g : Aut K) :
    q g ((p.val:ℝ)^i * u) = 0 := by
  have h2 : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have hp' := zero_lt_one.trans (Read366.pgt p)
  have hu' := hp.trans_le hu
  have ht : z N ≤ (p.val:ℝ)^i * u := calc
    _ ≤ lo*2^M := hupp
    _ = 2^M*lo := mul_comm _ _
    _ ≤ (p.val:ℝ)^i * u := mul_le_mul
      ((pow_le_pow_left₀ (by norm_num) h2 _).trans
        (pow_le_pow_right₀ (Read366.pgt p).le hi)) hu hp.le (by positivity)
  exact h.off_grid _ _ (by positivity) (fun hw => ht.not_gt hw.2)

omit [IsGalois ℚ K] in
theorem full_backward_zero (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hlow : lo ≤ z 0) (p : Nat.Primes) {u : ℝ} (hu : u ∈ Set.Ico lo (p.val*lo))
    (i : ℕ) (hi : 1 ≤ i) (g : Aut K) :
    q g (u / (p.val:ℝ)^i) = 0 := by
  have hp' := zero_lt_one.trans (Read366.pgt p)
  have hu' := hp.trans_le hu.1
  have ht : u / (p.val:ℝ)^i < z 0 := by
    apply (div_lt_iff₀ (pow_pos hp' i)).mpr
    calc
      _ < p.val * lo := hu.2
      _ = lo * (p.val:ℝ)^1 := by rw [pow_one,mul_comm]
      _ ≤ _ := mul_le_mul hlow (pow_le_pow_right₀ (Read366.pgt p).le hi)
        (by positivity) (hp.le.trans hlow)
  exact h.off_grid _ _ (by positivity) (fun hw => ht.not_ge hw.1)

theorem fullFn_zero (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hlarge : z N ≤ p.val*lo) (hd : ord p (discr K : ℂ_[p]) = 0)
    (M : ℕ) (v : PPlace K p.val) {u : ℝ} (hu : lo ≤ u) :
    fullFn M v q u = 0 := by
  have hpos := hp.trans_le hu
  have hq (i : Fin M) (hi : 0 < i.val) (g : Aut K) :
      q g ((p.val:ℝ)^i.val*u) = 0 := by
    have hp' := zero_lt_one.trans (Read366.pgt p)
    have ht : z N ≤ (p.val:ℝ)^i.val*u := calc
      _ ≤ p.val*lo := hlarge
      _ = (p.val:ℝ)^1*lo := by rw [pow_one]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (Read366.pgt p).le hi) hu hp.le (by positivity)
    exact h.off_grid _ _ (by positivity) (fun hw => ht.not_gt hw.2)
  unfold fullFn fullTotal
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro g _
  apply sum_eq_zero
  intro a _
  dsimp only
  by_cases hi : 0 < i.val
  · rw [hq i hi,Nat.cast_zero,mul_zero]
  by_cases hj : 0 < j.val
  · rw [hq j hj,Nat.cast_zero,mul_zero,zero_mul]
  have hij : i = j := Fin.ext (by omega)
  subst j
  rw [fullKernel_diagonal_zero v i hd,zero_mul,zero_mul]

theorem fullContactPrime_zero (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hlarge : z N ≤ p.val*lo) (hd : ord p (discr K : ℂ_[p]) = 0) (M : ℕ) :
    fullContactPrime lo M q p = 0 := by
  apply sum_eq_zero
  intro v _
  unfold fullContactAt
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  rw [fullFn_zero h hp hlarge hd M v hu.1,zero_div]

theorem large_prime_band (x : ℝ) (hp : 0 < lo) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, x ≤ (p.val:ℝ)*lo := by
  obtain ⟨m,hm⟩ := exists_nat_gt (x/lo)
  have hf : {p : Nat.Primes | p.val < m}.Finite :=
    (Set.finite_Iio m).preimage (f:=fun p : Nat.Primes => p.val)
      (fun _ _ _ _ he => Subtype.ext he)
  apply Filter.eventually_cofinite.mpr
  apply hf.subset
  intro p h
  change ¬ x ≤ (p.val:ℝ)*lo at h
  change p.val < m
  have he := ((lt_div_iff₀ hp).mpr (lt_of_not_ge h)).trans hm
  exact_mod_cast he

theorem full_eventually_zero (h : ArchGridProfile N z q) (hp : 0 < lo) (M : ℕ) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, fullContactPrime lo M q p = 0 := by
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  filter_upwards [eventually_unit_at hd,large_prime_band (z N) hp] with p hd' hlarge
  unfold fullContactPrime
  apply sum_eq_zero
  intro v _
  have hv := (hd' v).log_eq
  rw [map_intCast] at hv
  unfold fullContactAt
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_right
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  rw [fullFn_zero h hp hlarge hv M v hu.1,zero_div]

theorem full_summable (h : ArchGridProfile N z q) (hp : 0 < lo) (M : ℕ) :
    Summable (fullContactPrime lo M q) := by
  have hf := Filter.eventually_cofinite.mp (full_eventually_zero h hp M)
  apply summable_of_ne_finset_zero (s:=hf.toFinset)
  intro p hp'
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hp'
  exact hp'

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.full_forward_zero
#print axioms Global366.SlotEnergy.full_backward_zero
#print axioms Global366.SlotEnergy.fullFn_zero
#print axioms Global366.SlotEnergy.fullContactPrime_zero
#print axioms Global366.SlotEnergy.large_prime_band
#print axioms Global366.SlotEnergy.full_eventually_zero
#print axioms Global366.SlotEnergy.full_summable
