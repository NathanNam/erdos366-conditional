import GainPacket

/-! Local contacts evaluated on the arithmetic prism. Include every
embedding over the fixed place, omitting only the coincident label. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

def embed (v : PPlace K p.val) (g : Aut K) : Fontaine.Branch p K :=
  ((atPlace p v).comp g.toAlgHom).toRingHom

def atBranch (v : PPlace K p.val) : Aut K ≃ Fontaine.Branch p K :=
  Equiv.ofBijective (embed v) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b h
      ext x
      exact (atPlace p v).injective (DFunLike.congr_fun h x)
    · rw [Fontaine.branch_card,RingOfIntegers.rank,← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ K)

theorem order_product {ι : Type} (s : Finset ι) (u : ι → ℂ_[p]) (hn : ∀ i ∈ s, u i ≠ 0) :
    ord p (∏ i ∈ s, u i) = ∑ i ∈ s, ord p (u i) := by
  simp only [ord,norm_prod, Real.log_prod (fun i hi => norm_ne_zero_iff.mpr (hn i hi)),
    ← sum_div,sum_neg_distrib]

variable (P : Prism p K)

def raw (i j : Fin 8) (a b : Fontaine.Branch p K) :=
  if i = j ∧ a = b then 0 else ord p (P.ev (i.val,a) (P.eta (j.val,b)))

omit [IsGalois ℚ K] in
theorem raw_nonneg (i j : Fin 8) (a b : Fontaine.Branch p K) : 0 ≤ raw P i j a b := by
  unfold raw
  split
  · exact le_rfl
  next h =>
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one _ _)))
      (Real.log_natCast_nonneg _)

omit [IsGalois ℚ K] in
theorem raw_row (i j : Fin 8) (a : Fontaine.Branch p K) :
    (∑ b, raw P i j a b) =
      ord p (P.ev (i.val,a) (if i=j then P.coeta (i.val,a) else ∏ b, P.eta (j.val,b))) := by
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,Prism.coeta,map_prod,order_product]
    · rw [← sum_erase_add _ (fun b => raw P i i a b) (mem_univ a),
        show raw P i i a a = 0 by simp [raw], add_zero]
      apply sum_congr rfl
      intro b hb
      exact ite_eq_right (fun he => (mem_erase.mp hb).1 he.2.symm)
    · intro b hb
      exact P.ev_eta_ne fun he => (mem_erase.mp hb).1 (congrArg Prod.snd he).symm
  · rw [ite_eq_right h,map_prod,order_product]
    · exact sum_congr rfl fun _ _ => ite_eq_right (fun he => h he.1)
    · intro b _
      exact P.ev_eta_ne fun he => h (Fin.ext (congrArg Prod.fst he))

theorem raw_sum (v : PPlace K p.val) (i j : Fin 8) :
    (∑ g, ∑ h, raw (actual (prism p) K) i j (atBranch v g) (atBranch v h)) =
      ord p (productContact (prism p) K (branches p K) i j) := by
  let W := actual (prism p) K
  let f (a : Fontaine.Branch p K) := W.ev (i.val,a)
    (if i=j then W.coeta (i.val,a) else ∏ b, W.eta (j.val,b))
  have hn (a : Fontaine.Branch p K) : f a ≠ 0 := by
    unfold f
    split
    · exact W.ev_coeta_self _
    next h =>
      rw [map_prod,prod_ne_zero_iff]
      exact fun b _ => W.ev_eta_ne fun he => h (Fin.ext (congrArg Prod.fst he))
  unfold productContact
  rw [order_product _ _ (fun g _ => hn (branches p K g))]
  change _ = ∑ g, ord p (f (branches p K g))
  rw [Equiv.sum_comp (branches p K) (fun a => ord p (f a))]
  rw [← Equiv.sum_comp (atBranch v) (fun a => ord p (f a))]
  apply sum_congr rfl
  intro g _
  rw [Equiv.sum_comp (atBranch v) (raw W i j (atBranch v g))]
  exact raw_row W i j _

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.raw_nonneg
#print axioms Global366.SlotEnergy.raw_row
#print axioms Global366.SlotEnergy.raw_sum
