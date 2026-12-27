import OAI.NumberTheory.Beal.Jets.PrismTensor
import PivotSchedule

/-! Aggregate change of parameter in the Beal prism. At any shift, the
product of the evaluated cofactors has the norm of the discriminant.
The argument avoids having to identify each branch with a particular
completion or to prove the Eisenstein different formula. -/
namespace Global366.Change
open OAI.NumberTheory.Beal.Jets NumberField Finset Fontaine
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] (P : Prism p E) (s : ℕ)

/-- Vanishing on a set of branches gives divisibility by their full
product, even though the corresponding ideals need not be comaximal. -/
theorem joint_zero (S : Finset (Branch p E)) (x : P.R)
    (h : ∀ τ ∈ S, P.ev (s,τ) x = 0) :
    (∏ τ ∈ S, P.eta (s,τ)) ∣ x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | @insert σ S hn ih =>
    obtain ⟨y,rfl⟩ := (P.ker _ _).mp (h σ (mem_insert_self _ _))
    rw [prod_insert hn]
    apply mul_dvd_mul_left
    apply ih
    intro τ ht
    have he := h τ (mem_insert_of_mem ht)
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left
      (P.ev_eta_ne (fun hh => hn ((show τ = σ from congrArg Prod.snd hh) ▸ ht)))

section Ordered
variable [LinearOrder (Branch p E)]

def prior (S : Finset (Branch p E)) (τ : Branch p E) :=
  ∏ υ ∈ S.filter (· < τ), P.eta (s,υ)

/-- Integral interpolation using the branch generators as successive
Newton products. The coefficients in the evaluation field are integral. -/
theorem interpolate (S : Finset (Branch p E)) (x : P.R) :
    ∃ c : Branch p E → ℂ_[p], (∀ τ, ‖c τ‖ ≤ 1) ∧
    ∀ σ ∈ S, P.ev (s,σ) x = ∑ τ ∈ S, P.ev (s,σ) (prior P s S τ) * c τ := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0,by simp,by simp⟩
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => (ha a h).false
    obtain ⟨c,hc,he⟩ := ih
    let r := x - ∑ τ ∈ S, prior P s S τ * P.teich s (c τ)
    have hr (σ : Branch p E) :
        P.ev (s,σ) r = P.ev (s,σ) x - ∑ τ ∈ S, P.ev (s,σ) (prior P s S τ) * c τ := by
      simp only [r,map_sub,map_sum,map_mul,P.ev_teich s σ _ (hc _)]
    obtain ⟨y,hy⟩ := joint_zero P s S r (fun τ ht => by rw [hr,he τ ht,sub_self])
    let d := Function.update c a (P.ev (s,a) y)
    have hd (τ) (ht : τ ∈ S) : d τ = c τ := Function.update_of_ne (ha τ ht).ne _ _
    refine ⟨d,?_,?_⟩
    · intro τ
      by_cases h : τ = a
      · subst τ
        simp only [d,Function.update_self]
        exact P.norm_ev_le_one _ _
      · rw [show d τ = c τ from Function.update_of_ne h _ _]
        exact hc τ
    intro σ hs
    have ep (τ) (ht : τ ∈ S) : prior P s (insert a S) τ = prior P s S τ := by
      simp only [prior,filter_insert,ite_eq_right (not_lt.mpr (ha τ ht).le)]
    have ea : prior P s (insert a S) a = ∏ τ ∈ S, P.eta (s,τ) := by
      rw [prior,filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem ha]
    rw [sum_insert hn,ea]
    have hm : (∑ τ ∈ S, P.ev (s,σ) (prior P s (insert a S) τ) * d τ) =
        ∑ τ ∈ S, P.ev (s,σ) (prior P s S τ) * c τ := by
      exact sum_congr rfl fun τ ht => by rw [hd τ ht,ep τ ht]
    rw [hm,← sub_eq_iff_eq_add,← hr,hy,map_mul]
    rcases mem_insert.mp hs with rfl|hs
    · simp only [d,Function.update_self]
    · rw [map_prod,prod_eq_zero hs (P.ev_eta_self (s,σ)),zero_mul,zero_mul]

def lowerMatrix : Matrix (Branch p E) (Branch p E) ℂ_[p] :=
  Matrix.of fun σ τ => P.ev (s,σ) (prior P s univ τ)

theorem lower_tri : (lowerMatrix P s).IsLowerTriangular := by
  intro σ τ h
  change P.ev (s,σ) (prior P s univ τ) = 0
  rw [prior,map_prod]
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ σ,h⟩) (P.ev_eta_self (s,σ))

theorem basis_bound :
    ‖(discr E : ℂ_[p])‖ ≤ ‖(lowerMatrix P s).det‖^2 := by
  choose c hc he using fun τ : Branch p E => interpolate P s univ (P.of (arithBasis p E τ))
  let C := Matrix.of fun σ τ : Branch p E => c τ σ
  let B := Matrix.of fun σ τ : Branch p E => σ (arithBasis p E τ)
  have hb : B = lowerMatrix P s * C := by
    ext σ τ
    have h := he τ σ (mem_univ _)
    rw [P.ev_of] at h
    simpa only [B,C,lowerMatrix,Matrix.of_apply,Matrix.mul_apply] using h
  have hd : ‖C.det‖ ≤ 1 := by
    obtain ⟨σ⟩ : Nonempty (Branch p E) := inferInstance
    let D := Matrix.of fun i j : Branch p E => P.teich s (c j i)
    have hm : C = (P.ev (s,σ)).mapMatrix D := by
      ext i j
      exact (P.ev_teich s σ (c j i) (hc j i)).symm
    rw [hm,← RingHom.map_det]
    exact P.norm_ev_le_one _ _
  have h : B.det ^ 2 = (discr E : ℂ_[p]) := branch_det
  rw [← h,hb,Matrix.det_mul,norm_pow,norm_mul,mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hd)

theorem triangular_norm :
    (∏ σ, ∏ τ ∈ univ.filter (· < σ), ‖P.ev (s,σ) (P.eta (s,τ))‖)^2 =
      ‖(discr E : ℂ_[p])‖ := by
  have hb := basis_bound P s
  rw [Matrix.det_of_isLowerTriangular _ (lower_tri P s)] at hb
  simp only [lowerMatrix,Matrix.of_apply,prior,map_prod,norm_prod] at hb
  apply le_antisymm _ hb
  have hp (σ : Branch p E) (τ : Branch p E) (h : τ ∈ univ.filter (· < σ)) :
      0 < ‖P.ev (s,σ) (P.eta (s,τ))‖ := by
    have hlt : τ < σ := (mem_filter.mp h).2
    exact norm_pos_iff.mpr (P.ev_eta_ne fun he => hlt.ne' (congrArg Prod.snd he))
  have hdiag := fun (σ : Branch p E) => Finset.prod_pos (hp σ)
  have hh := prod_pos (s := univ) (fun σ _ => hdiag σ)
  have hd := norm_pos_iff.mpr (show (discr E : ℂ_[p]) ≠ 0 by exact_mod_cast discr_ne_zero E)
  rw [← Real.log_le_log_iff (pow_pos hh _) hd,Real.log_pow,Real.log_prod
    (fun σ _ => (hdiag σ).ne'),Nat.cast_ofNat]
  simp_rw [Real.log_prod (fun τ h => (hp _ τ h).ne')]
  exact P.contact_discr s
end Ordered

private theorem directed (r : Branch p E → Branch p E → Prop) [DecidableRel r]
    (order : LinearOrder (Branch p E)) (hr : ∀ σ τ, r σ τ ↔ @LT.lt _ order.toLT σ τ) :
    (∏ σ, ∏ τ ∈ univ.filter (fun τ => r τ σ), ‖P.ev (s,σ) (P.eta (s,τ))‖)^2 =
      ‖(discr E : ℂ_[p])‖ := by
  have h (σ : Branch p E) : univ.filter (fun τ => r τ σ) = univ.filter (· < σ) :=
    Finset.ext fun _ => by simp only [mem_filter,hr]
  simp_rw [h]
  exact triangular_norm P s

theorem cofactor_product :
    ‖∏ σ, P.ev (s,σ) (P.coeta (s,σ))‖ = ‖(discr E : ℂ_[p])‖ := by
  let O : LinearOrder (Branch p E) := LinearOrder.lift' (Fintype.equivFin (Branch p E))
    (Fintype.equivFin _).injective
  have h₁ := directed P s (· < ·) O (fun _ _ => Iff.rfl)
  have h₂ := directed P s (· > ·) (@OrderDual.instLinearOrder _ O) (fun _ _ => Iff.rfl)
  have he (σ : Branch p E) :
      ‖P.ev (s,σ) (P.coeta (s,σ))‖ =
        (∏ τ ∈ univ.filter (· < σ), ‖P.ev (s,σ) (P.eta (s,τ))‖) *
        (∏ τ ∈ univ.filter (· > σ), ‖P.ev (s,σ) (P.eta (s,τ))‖) := by
    have hset (dec : DecidableEq (Branch p E)) : @Finset.erase _ dec univ σ =
        univ.filter (· ≠ σ) := by ext τ; simp
    rw [Prism.coeta,map_prod,norm_prod,hset,prod_filter,prod_filter,prod_filter,← prod_mul_distrib]
    apply prod_congr rfl
    intro τ _
    rcases lt_trichotomy τ σ with h|h|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_prod]
  simp_rw [he]
  rw [prod_mul_distrib,mul_pow,h₁,h₂,sq]

end
end Global366.Change
#print axioms Global366.Change.interpolate
#print axioms Global366.Change.basis_bound
#print axioms Global366.Change.triangular_norm
#print axioms Global366.Change.cofactor_product

