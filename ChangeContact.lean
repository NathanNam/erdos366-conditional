import ChangeRank

/-! Finite contact from products of actual branch parameters.
At equal slots the cofactor omits the branch itself. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open NumberField
variable (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
variable (σ : Fin e ≃ Fontaine.Branch p K)

def productContact (i j : Fin 8) :=
  let P := actual F K
  ∏ g, P.ev (i.val,σ g)
    (if i=j then P.coeta (i.val,σ g) else ∏ τ, P.eta (j.val,τ))

theorem contact_value (i j : Fin 8) :
    VExact p.val (productContact F K σ i j)
      ((e:ℝ)*(fontaineData p 8).raw i j + if i=j then ord p (discr K : ℂ_[p]) else 0) := by
  by_cases h : i=j
  · subst j
    simp only [productContact,ite_true,(fontaineData p 8).diag,mul_zero,zero_add]
    exact (numberFrame F K σ).product i.val
  · simp only [productContact,ite_eq_right h,add_zero,← (actual F K).xi_eq_prod,← actual_xi,actual_ev,
      prod_const,card_univ,Fintype.card_fin]
    exact (fontaine_contact F h).pow e

def branchContact (f : Fin 8 → ℝ) :=
  (∑ i, ∑ j, 1/(p.val:ℝ)^i.val * ord p (productContact F K σ i j) * f j * f i) / 2

theorem contact_change (f : Fin 8 → ℝ) :
    branchContact F K σ f = (e:ℝ)*(fontaineData p 8).C f +
      ord p (discr K : ℂ_[p])/2 * mass p f := by
  have h i j : ord p (productContact F K σ i j) =
      (e:ℝ)*(fontaineData p 8).raw i j + if i=j then ord p (discr K : ℂ_[p]) else 0 :=
    (contact_value F K σ i j).log_eq
  rw [branchContact,(fontaineData p 8).double_sum,mass]
  have he (i : Fin 8) :
      (∑ j, 1/(p.val:ℝ)^i.val * ord p (productContact F K σ i j) * f j * f i) =
      (e:ℝ) * (∑ j, (fontaineData p 8).contact i j * f j * f i) +
        ord p (discr K : ℂ_[p]) * (1/(p.val:ℝ)^i.val * f i ^ 2) := by
    simp_rw [h]
    simp only [mul_add,add_mul,sum_add_distrib,mul_ite,ite_mul,zero_mul,mul_zero,
      sum_ite_eq,mem_univ,ite_true]
    rw [mul_sum]
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [PivotMean.Data.contact]
      change _ = (e:ℝ)*(1/(p.val:ℝ)^i.val * (fontaineData p 8).raw i j * f j * f i)
      ring
    · ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  ring

end
end Global366.Change

#print axioms Global366.Change.contact_value
#print axioms Global366.Change.contact_change
