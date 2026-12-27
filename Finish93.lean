import Heights93
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
The definition Nat.Full and the factorization argument below are adapted
from Formal Conjectures and @woud420's reduction linked below.
Here the factorization also realizes a second monomial exactly.
-/
namespace Nat
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

theorem prod_primeFactors_pow_eq_self93 {n : ℕ} (h : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have hh := Nat.prod_factorization_pow_eq_self h
  rwa [Nat.prod_factorization_eq_prod_primeFactors] at hh
end Nat

namespace Weighted93
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/305ce9bb707b48e7fa50bd6cc6c8a2fefbacba94/reductions/Erdos366.erdos_366.variants.weaker.R2.lean#L22-L60 (via LTS Wiki)
private theorem sf_primes (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hs ih =>
    have hpr := hp p (by simp)
    have hc : ∀ q ∈ S, Nat.Prime q := fun q h => hp q (by simp [h])
    rw [prod_insert hs, Nat.squarefree_mul_iff]
    refine ⟨hpr.coprime_iff_not_dvd.mpr ?_,hpr.squarefree,ih hc⟩
    intro hd
    have hn : ∏ q ∈ S, q ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun q h => (hc q h).ne_zero)
    have h' := Nat.mem_primeFactors.mpr ⟨hpr,hd,hn⟩
    rw [Nat.primeFactors_prod hc] at h'
    exact hs h'

theorem cube_full_factors {n : ℕ} (hn : 0 < n) (hf : Nat.Full 3 n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Squarefree (b*c) ∧
    n = a^3*b^4*c^5 ∧ weight n = a^6*b^11*c^16 := by
  let e := n.factorization
  let A (p : ℕ) := p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1)
  let B (p : ℕ) := if e p % 3 = 1 then p else 1
  let C (p : ℕ) := if e p % 3 = 2 then p else 1
  let P := n.primeFactors
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primeFactors.mp h).1
  have hpos (p : ℕ) (h : p ∈ P) := (hp p h).pos
  have hA : 0 < ∏ p ∈ P, A p := Finset.prod_pos (fun p h => pow_pos (hpos p h) _)
  have hB : 0 < ∏ p ∈ P, B p := Finset.prod_pos (fun p h => by dsimp [B]; split; exact hpos p h; decide)
  have hC : 0 < ∏ p ∈ P, C p := Finset.prod_pos (fun p h => by dsimp [C]; split; exact hpos p h; decide)
  refine ⟨∏ p ∈ P,A p,∏ p ∈ P,B p,∏ p ∈ P,C p,hA,hB,hC,?_⟩
  have hsf : Squarefree ((∏ p ∈ P,B p) * ∏ p ∈ P,C p) := by
    apply Squarefree.squarefree_of_dvd _ (sf_primes P hp)
    rw [← prod_mul_distrib]
    apply prod_dvd_prod_of_dvd
    intro p _
    unfold B C
    split_ifs <;> first | omega | simp
  refine ⟨hsf,?_,?_⟩
  · rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_primeFactors_pow_eq_self93 hn.ne']
    change (∏ p ∈ P,p ^ e p) = _
    apply prod_congr rfl
    intro p hpP
    have he : 3 ≤ e p := ((hp p hpP).pow_dvd_iff_le_factorization hn.ne').mp (hf p hpP)
    have hnorm (j : ℕ) (hj : j < 3) (h : e p % 3 = j) :
        e p = (e p/3 - if j=0 then 0 else 1)*3 +
          (if j=1 then 4 else 0) + (if j=2 then 5 else 0) := by
      interval_cases j <;> simp_all <;> omega
    have hmod : e p % 3 < 3 := Nat.mod_lt _ (by norm_num)
    by_cases hz : e p % 3 = 0
    · have h : (e p/3)*3 = e p := by omega
      simp [A,B,C,hz,← pow_mul,h]
    by_cases ho : e p % 3 = 1
    · simp [A,B,C,ho,← pow_mul,← pow_add]
      congr 1
      have h := hnorm _ (by norm_num) ho
      simp at h
      omega
    have ht : e p % 3 = 2 := by omega
    simp [A,B,C,ht,← pow_mul,← pow_add]
    congr 1
    have h := hnorm _ (by norm_num) ht
    simp at h
    omega
  

  · rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
    change (∏ p ∈ P,p ^ wt (e p)) = _
    apply prod_congr rfl
    intro p hpP
    have he : 3 ≤ e p := ((hp p hpP).pow_dvd_iff_le_factorization hn.ne').mp (hf p hpP)
    by_cases hz : e p % 3 = 0
    · have h : wt (e p) = e p/3*6 := by unfold wt; omega
      simp [A,B,C,hz,← pow_mul,h]
    by_cases ho : e p % 3 = 1
    · have h : wt (e p) = (e p/3-1)*6+11 := by unfold wt; omega
      simp [A,B,C,ho,← pow_mul,← pow_add,h]
    have ht : e p % 3 = 2 := by omega
    have h : wt (e p) = (e p/3-1)*6+16 := by unfold wt; omega
    simp [A,B,C,ht,← pow_mul,← pow_add,h]

def Neighbours (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ Nat.Full 3 a ∧ Nat.Full 2 b ∧ (a+1=b ∨ b+1=a)

def Analytic : Prop := ∀ a b : ℕ, Neighbours a b → 2^60 ≤ a → Raw a

/-- The explicit finite computation is separate from Lean. -/
def Scan : Prop :=
  ∀ x y z b : ℕ, 0 < x → 0 < y → 0 < z → 0 < b →
    Squarefree (y*z) → Nat.Full 2 b →
    (x^3*y^4*z^5+1=b ∨ b+1=x^3*y^4*z^5) →
    (x^3*y^4*z^5 ≤ 2^60 ∨ x^6*y^11*z^16 ≤ 2^186) →
    (x^3*y^4*z^5=8 ∧ b=9) ∨ (x^3*y^4*z^5=12167 ∧ b=12168)

theorem classified (h : Analytic) (f : Scan) {a b : ℕ} (hab : Neighbours a b) :
    (a=8 ∧ b=9) ∨ (a=12167 ∧ b=12168) := by
  have hb : a ≤ 2^60 ∨ weight a ≤ 2^186 := by
    rcases le_or_gt a (2^60) with hs|hl
    · exact Or.inl hs
    · exact Or.inr (cutoff hab.1 (from_raw hl.le (h a b hab hl.le))).le
  obtain ⟨x,y,z,hx,hy,hz,hs,ha,hw⟩ := cube_full_factors hab.1 hab.2.2.1
  rw [hw,ha] at hb
  obtain ⟨_,hpos,_,h2,hadj⟩ := hab
  rw [ha] at hadj ⊢
  exact f x y z b hx hy hz hpos hs h2 hadj hb

theorem original (h : Analytic) (f : Scan) :
    ¬ ∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  have hp : Neighbours (n+1) n := ⟨Nat.succ_pos _,hn,h3,h2,Or.inr rfl⟩
  rcases classified h f hp with hx|hx <;> omega

theorem reverse (h : Analytic) (f : Scan) {n : ℕ} (hn : 0 < n)
    (h3 : Nat.Full 3 n) (h2 : Nat.Full 2 (n+1)) : n = 8 ∨ n = 12167 := by
  have hp : Neighbours n (n+1) := ⟨hn,Nat.succ_pos _,h3,h2,Or.inl rfl⟩
  rcases classified h f hp with hx|hx <;> omega
end Weighted93
