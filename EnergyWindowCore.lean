import EnergyContact
import EnergyArchSource

/-! Arithmetic contacts on the band [lo,p·lo) with any finite number
of forward shifts. The shifted prism and the embedding convention agree
with the earlier eight-shift contact. -/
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
def fullRaw (P : Prism p K) (i j : Fin M) (a b : Fontaine.Branch p K) :=
  if i = j ∧ a = b then 0 else ord p (P.ev (i.val,a) (P.eta (j.val,b)))

def fullKernel (v : PPlace K p.val) (i j : Fin M) (g h : Aut K) :=
  fullRaw (actual (prism p) K) i j (atBranch v g) (atBranch v h)

def fullTotal (v : PPlace K p.val) (a : Fin M → Aut K → ℝ) :=
  (∑ i : Fin M, ∑ j : Fin M, 1/(p.val:ℝ)^i.val *
    ∑ g, ∑ h, fullKernel v i j g h * a j h * a i g) / 2

def fullFn (M : ℕ) (v : PPlace K p.val) (q : Profile (Aut K)) (u : ℝ) :=
  fullTotal v (M:=M) (fun i g => q g ((p.val:ℝ)^i.val*u))

def fullContactAt (lo : ℝ) (M : ℕ) (v : PPlace K p.val) (q : Profile (Aut K)) :=
  Real.log p.val * ∫ u in Set.Ico lo (p.val*lo), fullFn M v q u / u^2

def fullContactPrime (lo : ℝ) (M : ℕ) (q : Profile (Aut K)) (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight * fullContactAt lo M v q

def fullContact (lo : ℝ) (M : ℕ) (q : Profile (Aut K)) :=
  ∑' p, fullContactPrime lo M q p

theorem fullFn_eq (v : PPlace K p.val) (q : Profile (Aut K)) :
    fullFn 8 v q = contactFn v q := rfl

theorem fullContactAt_eq (v : PPlace K p.val) (q : Profile (Aut K)) :
    fullContactAt 1 8 v q = contactAt v q := by
  rw [fullContactAt,mul_one,fullFn_eq]
  rfl

theorem fullContactPrime_eq (q : Profile (Aut K)) (p : Nat.Primes) :
    fullContactPrime 1 8 q p = contactPrime q p := by
  simp only [fullContactPrime,contactPrime,fullContactAt_eq]

theorem fullContact_eq (q : Profile (Aut K)) : fullContact 1 8 q = contact q :=
  tsum_congr (fullContactPrime_eq q)

theorem fullKernel_nonneg (v : PPlace K p.val) (i j : Fin M) (g h : Aut K) :
    0 ≤ fullKernel v i j g h := by
  unfold fullKernel fullRaw
  split
  · exact le_rfl
  · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
      ((actual (prism p) K).norm_ev_le_one _ _))) (Real.log_natCast_nonneg _)

omit [IsGalois ℚ K] in
theorem fullRaw_coeta (P : Prism p K) (i : Fin M) (a : Fontaine.Branch p K) :
    (∑ b, fullRaw P i i a b) = ord p (P.ev (i.val,a) (P.coeta (i.val,a))) := by
  rw [Prism.coeta,map_prod,order_product]
  · rw [← sum_erase_add _ (fun b => fullRaw P i i a b) (mem_univ a),
      show fullRaw P i i a a = 0 by simp [fullRaw],add_zero]
    apply sum_congr rfl
    intro b hb
    exact ite_eq_right (fun he => (mem_erase.mp hb).1 he.2.symm)
  · intro b hb
    exact P.ev_eta_ne fun he => (mem_erase.mp hb).1 (congrArg Prod.snd he).symm

theorem fullKernel_diagonal_sum (v : PPlace K p.val) (i : Fin M) :
    (∑ g, ∑ h, fullKernel v i i g h) = ord p (discr K : ℂ_[p]) := by
  let P := actual (prism p) K
  let w (a : Fontaine.Branch p K) := P.ev (i.val,a) (P.coeta (i.val,a))
  have he := (parameter_exact K (branches p K) P i.val).log_eq
  change ord p (∏ g, w (branches p K g)) = _ at he
  rw [order_product _ _ (fun g _ => P.ev_coeta_self _),
    Equiv.sum_comp (branches p K) (fun a => ord p (w a)),
    ← Equiv.sum_comp (atBranch v) (fun a => ord p (w a))] at he
  apply Eq.trans _ he
  apply sum_congr rfl
  intro g _
  unfold fullKernel
  rw [Equiv.sum_comp (atBranch v) (fullRaw P i i (atBranch v g))]
  exact fullRaw_coeta P i _

theorem fullKernel_diagonal_zero (v : PPlace K p.val) (i : Fin M)
    (hd : ord p (discr K : ℂ_[p]) = 0) (g h : Aut K) : fullKernel v i i g h = 0 := by
  have he := (fullKernel_diagonal_sum v i).trans hd
  have hrow := (sum_eq_zero_iff_of_nonneg (fun g _ =>
    sum_nonneg (fun h _ => fullKernel_nonneg v i i g h))).mp he g (mem_univ _)
  exact (sum_eq_zero_iff_of_nonneg (fun h _ => fullKernel_nonneg v i i g h)).mp
    hrow h (mem_univ _)

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.fullFn_eq
#print axioms Global366.SlotEnergy.fullContactAt_eq
#print axioms Global366.SlotEnergy.fullContactPrime_eq
#print axioms Global366.SlotEnergy.fullContact_eq
#print axioms Global366.SlotEnergy.fullKernel_nonneg
#print axioms Global366.SlotEnergy.fullRaw_coeta
#print axioms Global366.SlotEnergy.fullKernel_diagonal_sum
#print axioms Global366.SlotEnergy.fullKernel_diagonal_zero
