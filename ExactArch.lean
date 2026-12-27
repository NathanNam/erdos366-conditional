import Heights93
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- The quartic is part of the statement. Its complex roots, with multiplicity,
   are determined by the two integers. No hypothetical frame is used. -/
noncomputable section
namespace Profile366
open Polynomial Weighted93 Real Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

def signed (a b : ℕ) : ℂ := if a < b then 64*a else -(64*a)

def quartic (a b : ℕ) : ℂ[X] :=
  (X-1)*(X-9)^3 - C (signed a b) * X^3

def rootTerm (z : ℂ) : ℝ := log (1+‖z‖^(1/3:ℝ))
def arch (a b : ℕ) : ℝ :=
  (((quartic a b).roots.map rootTerm).sum)/4 + log 3/2

theorem monic (a b : ℕ) : (quartic a b).Monic := by
  unfold quartic
  monicity!

theorem degree_four (a b : ℕ) : (quartic a b).natDegree=4 := by
  unfold quartic
  compute_degree!

theorem product_roots (a b : ℕ) : (quartic a b).roots.prod = 729 := by
  have h := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (monic a b)
  rw [degree_four, coeff_zero_eq_eval_zero] at h
  norm_num [quartic] at h
  exact h.symm

private theorem enum {α : Type} (s : Multiset α) (n : ℕ) (hn : s.card=n) :
    ∃ z : Fin n → α, s = ↑(List.ofFn z) := by
  have h : s.toList.length=n := by simpa
  rw [← h]
  exact ⟨s.toList.get, by rw [List.ofFn_get,Multiset.coe_toList]⟩

theorem arch_upper {a b : ℕ} (ha : 2^60 ≤ a) :
    arch a b ≤ log a / 12 + log 2 / 2 + log 3 / 2 + 0.010 := by
  obtain ⟨z,hz⟩ := enum (quartic a b).roots 4
    ((IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (degree_four _ _))
  have pr : (∏ i, z i)=729 := by
    have := product_roots a b
    rw [hz,Multiset.prod_coe,List.prod_ofFn] at this
    exact this
  have nr : (∏ i, ‖z i‖)=729 := by
    rw [← norm_prod,pr]
    norm_num
  have co : ‖signed a b‖ = 64*(a:ℝ) := by
    unfold signed
    split <;> simp
  have radii (i : Fin 4) : Radius a ‖z i‖ := by
    have nz : z i ≠ 0 := (prod_ne_zero_iff.mp (by rw [pr];norm_num : (∏ i, z i) ≠ 0)) i (mem_univ _)
    have h : z i ∈ (quartic a b).roots := by
      rw [hz, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨i,rfl⟩
    have r := (mem_roots (monic a b).ne_zero).mp h
    apply radius_of_root nz co
    exact sub_eq_zero.mp (by simpa [quartic,IsRoot.def] using r)
  have hA : Y ≤ a := by unfold Y;exact_mod_cast ha
  let u : Fin 4 → ℝ := fun i => ‖z i‖ ^ (1/3:ℝ)
  have hu (i : Fin 4) : 0<u i ∧ (u i)^3=‖z i‖ := by
    refine ⟨Real.rpow_pos_of_pos (radii i).1 _,?_⟩
    unfold u
    rw [←Real.rpow_mul_natCast (norm_nonneg _)];norm_num
  have val := heights hA (fun i => ‖z i‖) u radii nr hu
  unfold arch
  rw [hz,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn]
  change (∑ i, log (1+u i))/4+log 3/2 ≤ _
  linarith only [val]
end Profile366
end
#print axioms Profile366.arch_upper
