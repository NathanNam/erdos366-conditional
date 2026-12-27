import EnergyWindow

/-! Once the shifted window contains the support, its finite contact
is the sum over all pairs of nonnegative shifts. Enlarging the window
preserves the integrand, each place integral, and the sum over primes. -/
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


def windowTerm (v : PPlace K p.val) (q : Profile (Aut K)) (u : ℝ) (i j : ℕ) : ℝ :=
  1/(p.val:ℝ)^i * ∑ g, ∑ h,
    (if i = j ∧ atBranch v g = atBranch v h then 0 else
      ord p ((actual (prism p) K).ev (i,atBranch v g)
        ((actual (prism p) K).eta (j,atBranch v h)))) *
      q h ((p.val:ℝ)^j*u) * q g ((p.val:ℝ)^i*u)

theorem fullFn_range (M : ℕ) (v : PPlace K p.val) (q : Profile (Aut K)) (u : ℝ) :
    fullFn M v q u = (∑ i ∈ range M, ∑ j ∈ range M, windowTerm v q u i j)/2 := by
  unfold fullFn fullTotal
  apply congrArg (· / 2)
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range M, windowTerm v q u i j) M]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (windowTerm v q u i.val) M]
  apply sum_congr rfl
  intro j _
  simp only [windowTerm,fullKernel,fullRaw,Fin.ext_iff]

theorem windowTerm_zero (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) (v : PPlace K p.val) {u : ℝ} (hu : lo ≤ u)
    {i j : ℕ} (hij : M ≤ i ∨ M ≤ j) : windowTerm v q u i j = 0 := by
  unfold windowTerm
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro g _
  apply sum_eq_zero
  intro a _
  rcases hij with hi|hj
  · rw [full_forward_zero h hp hupp p hu i hi g,Nat.cast_zero,mul_zero]
  · rw [full_forward_zero h hp hupp p hu j hj a,Nat.cast_zero,mul_zero,zero_mul]

theorem fullFn_hasSum (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) (v : PPlace K p.val) {u : ℝ} (hu : lo ≤ u) :
    HasSum (fun ij : ℕ × ℕ => windowTerm v q u ij.1 ij.2 / 2) (fullFn M v q u) := by
  have ht : ∀ ij ∉ range M ×ˢ range M, windowTerm v q u ij.1 ij.2 = 0 := by
    rintro ⟨i,j⟩ hij
    simp only [mem_product,mem_range] at hij
    exact windowTerm_zero h hp hupp v hu (by dsimp; omega)
  have hs : HasSum (fun ij : ℕ × ℕ => windowTerm v q u ij.1 ij.2)
      (∑ ij ∈ range M ×ˢ range M, windowTerm v q u ij.1 ij.2) :=
    hasSum_sum_of_ne_finset_zero ht
  rw [fullFn_range]
  rw [Finset.sum_product] at hs
  exact hs.div_const 2

theorem fullFn_stable (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) {L : ℕ} (hL : M ≤ L)
    (v : PPlace K p.val) {u : ℝ} (hu : lo ≤ u) :
    fullFn L v q u = fullFn M v q u := by
  have htop : z N ≤ lo*2^L := hupp.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hL) hp.le)
  exact (fullFn_hasSum h hp htop v hu).unique (fullFn_hasSum h hp hupp v hu)

theorem fullContactAt_stable (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) {L : ℕ} (hL : M ≤ L) (v : PPlace K p.val) :
    fullContactAt lo L v q = fullContactAt lo M v q := by
  unfold fullContactAt
  apply congrArg (Real.log p.val * ·)
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  exact congrArg (· / u^2) (fullFn_stable h hp hupp hL v hu.1)

theorem fullContactPrime_stable (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) {L : ℕ} (hL : M ≤ L) (p : Nat.Primes) :
    fullContactPrime lo L q p = fullContactPrime lo M q p := by
  simp_rw [fullContactPrime,fullContactAt_stable h hp hupp hL]

theorem fullContact_stable (h : ArchGridProfile N z q) (hp : 0 < lo)
    (hupp : z N ≤ lo*2^M) {L : ℕ} (hL : M ≤ L) :
    fullContact lo L q = fullContact lo M q :=
  tsum_congr (fullContactPrime_stable h hp hupp hL)

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.fullFn_range
#print axioms Global366.SlotEnergy.windowTerm_zero
#print axioms Global366.SlotEnergy.fullFn_hasSum
#print axioms Global366.SlotEnergy.fullFn_stable
#print axioms Global366.SlotEnergy.fullContactAt_stable
#print axioms Global366.SlotEnergy.fullContactPrime_stable
#print axioms Global366.SlotEnergy.fullContact_stable
