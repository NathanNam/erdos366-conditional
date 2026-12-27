import OcticThreeBase
import OcticBase

/- Prime 3 for either sign of the square root. The rates concern the four
   original roots of a single quartic, before the common-factor correction. -/
namespace OcticThree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OcticGlobal
noncomputable section
set_option autoImplicit false

variable {X : Qbar} {w : Fin 4 → Qbar} {p : Nat.Primes}

theorem unmarked_of_integral (h : Factored X w) (hp : p.val = 3)
    (σ : Qbar →+* PadicAlgCl p.val)
    (hy : JBound (σ X) 0 0)
    (hu : VExact p.val (σ X+1) 0 ∧ VExact p.val (σ X-1) 0) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (w i)) (d i)) ∧
      -4 ≤ ∑ i, d i := by
  refine ⟨fun i => -1/2 - 2/3*padVal (σ (w i)), fun i => ?_, ?_⟩
  · have v := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))
    exact unmarked_gain hp v hy hu (h.map σ i) _
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.sum p σ,ite_eq_left hp]
    norm_num [Finset.sum_const]

theorem unmarked (h : Factored X w) (hp : p.val = 3)
    (σ : Qbar →+* PadicAlgCl p.val)
    (hy : JBound (σ X) 1 0 ∨ JExact (σ X) 0 0)
    (hu : VExact p.val (σ X+1) 0 ∧ VExact p.val (σ X-1) 0) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (w i)) (d i)) ∧
      -4 ≤ ∑ i, d i := by
  apply unmarked_of_integral h hp σ _ hu
  rcases hy with a|a
  · exact a.mono (by norm_num) le_rfl
  · exact a.bound

theorem marked (h : Factored X w) (hp : p.val = 3)
    (σ : Qbar →+* PadicAlgCl p.val) (flag : Bool) (m : ℕ) (hm : 3 ≤ m)
    (hc : JExact (8*(σ X+ε flag)) m ((m:ℝ)-1)) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (w i)) (d i)) ∧
      (m:ℝ)*(if flag then 0.54997 else 0.25052)-4 ≤ ∑ i, d i := by
  have hn (i) : σ (w i) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (h.nz i)
  obtain ⟨d,a,b⟩ := marked_gain hp flag (fun i => σ (w i)) hn
    (by exact_mod_cast hm) hc (h.eq_flag σ flag) (h.exact_flag σ flag hc.val)
  exact ⟨d,a,b.ge⟩

end
end OcticThree

#print axioms OcticThree.unmarked_of_integral
#print axioms OcticThree.unmarked
#print axioms OcticThree.marked

