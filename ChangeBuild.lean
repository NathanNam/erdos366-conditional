module
public import OAI.NumberTheory.Beal.Jets.PrismTensor
public import OAI.NumberTheory.Beal.Jets.Prism
import all OAI.NumberTheory.Beal.Jets.PrismConstruction

namespace Global366.Change
open OAI.NumberTheory.Beal.Jets
noncomputable section
variable {p : Nat.Primes} (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
public def actual : Prism p K := F.prism K
public def actualIncl : F.A →+* (actual F K).R := F.incl K
public theorem actual_ev (s : ℕ) (σ : Fontaine.Branch p K) (x : F.A) :
    (actual F K).ev (s,σ) (actualIncl F K x) = F.atShift s x := F.ev_incl s σ x
public theorem actual_xi (s : ℕ) :
    actualIncl F K (F.ξ s) = (actual F K).xi s := by change F.incl K (F.ξ s) = F.xi K s; unfold Fontaine.xi; rfl
public theorem actual_cover (x : (actual F K).R) :
    ∃ c : Fontaine.Branch p K → F.A, x = ∑ l,
        (actual F K).of (Fontaine.arithBasis p K l) * actualIncl F K (c l) := by
  change ∃ c : Fontaine.Branch p K → F.A, (x : F.R K) =
    ∑ l, F.const K (Fontaine.arithBasis p K l) * F.incl K (c l)
  refine ⟨(F.basis K).repr x,?_⟩
  conv_lhs => rw [← (F.basis K).sum_repr x]
  apply Finset.sum_congr rfl
  intro l _
  rw [F.basis_apply,mul_comm]
  exact Algebra.smul_def ((F.basis K).repr x l) (F.const K (Fontaine.arithBasis p K l))

end
end Global366.Change
#print axioms Global366.Change.actual_cover
