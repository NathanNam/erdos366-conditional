import BoxCover
import DegreeStrong

/-! Necessary conditions for failure of the relaxed finite comparison.
The three thresholds reflect the height lower bound for the negative cover. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

set_option exponentiation.threshold 600
variable {a : ℕ} {u x y : E} {e : E →ₐ[ℚ] ℂ}
variable {S : Finset Nat.Primes} {T : Family E}

def ManyLines (a : ℕ) (S : Finset Nat.Primes) (T : Family E) : Prop :=
  ∀ L : Finset Flag, Covers S T L →
    2 ≤ L.card ∧ (2^80 ≤ a → 3 ≤ L.card) ∧ (2^172 ≤ a → 4 ≤ L.card)

theorem necessary_lines (ha : 2^60 ≤ a) (hn : Nonrational x y) (ho : Off S x y)
    (ht : admissible S x y T)
    (hl : Real.log a/24 + Real.log 2/4 + Real.log 3/16 ≤ height S x y)
    (hf : boxTarget S x y < gain S T) : ManyLines a S T := by
  have hlt : Target x y S < gain S T := by
    rw [boxTarget] at hf
    linarith only [hf,show 0 ≤ allowance (height S x y) from le_max_left ..]
  have hb (n : ℕ) (h : 2^n ≤ a) : n * Real.log 2 ≤ Real.log a := by
    have H := Real.log_le_log (by positivity : (0:ℝ) < 2^n) (by exact_mod_cast h : (2:ℝ)^n ≤ a)
    rwa [Real.log_pow] at H
  intro L hc
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    refine hlt.not_ge (sparse_one hn ho ht ⟨L,hc,by omega⟩ ?_)
    have H := hb 60 ha
    push_cast at H
    linarith only [hl,H,Real.log_two_gt_d9,Spectral93.log_three.1]
  · intro h80
    by_contra! h
    refine hlt.not_ge (sparse_two_joint hn ho ht ⟨L,hc,by omega⟩ ?_)
    have H := hb 80 h80
    push_cast at H
    linarith only [hl,H,Real.log_two_gt_d9,Spectral93.log_three.1]
  · intro h172
    by_contra! h
    refine hf.not_ge (relaxed_three hn ho ht ⟨L,hc,by omega⟩ ?_)
    have H := hb 172 h172
    push_cast at H
    linarith only [hl,H,Real.log_two_gt_d9,Spectral93.log_three.1]

def Core (a : ℕ) (S : Finset Nat.Primes) (x y : E) (T : Family E) : Prop :=
  BoxFamily S x y T ∧ gain S T = boxSum S x y ∧ Interior S T ∧
  spent S T < 239 ∧ ManyLines a S T ∧
  (∀ L : Finset Flag, Covers S T L →
    mass * height S x y + allowance (height S x y) + 1/1100 <
      (∑ f ∈ L, rate f * contactSum S f x y) + (Profile366.contact-Asource)/2)

/-- A failure can occur only at one of the eight chosen representatives.
No arithmetic conditions on consecutive numbers occur in this statement. -/
def CoreComparison : Prop :=
  ∀ (a : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (u : E) (S : Finset Nat.Primes), Instance a E e u S →
    let x := 1-u
    let y := fixedZ E-(fixedZ E)^2*u
    Module.finrank ℚ E ≤ 10368 → (minpoly ℚ (y/x)).natDegree ≤ 48 →
    1.974 ≤ height S x y → height S x y ≤ 14 →
    ∀ T : Family E, Core a S x y T → gain S T ≤ boxTarget S x y

variable [IsGalois ℚ E]

theorem core_of_failure (hi : Instance a E e u S)
    (hf : boxTarget S (1-u) (fixedZ E-(fixedZ E)^2*u) <
      boxSum S (1-u) (fixedZ E-(fixedZ E)^2*u)) :
    ∃ T : Family E, Core a S (1-u) (fixedZ E-(fixedZ E)^2*u) T ∧
      ∃ U : Family E, Wdata (1-u) (fixedZ E-(fixedZ E)^2*u) U ∧
       Stable (1-u) (fixedZ E-(fixedZ E)^2*u) U ∧
       (∀ p ∈ S, U p = T p) ∧ (∀ p ∉ S, ∀ v, (U p v).w=0) ∧
       ¬estimate (1-u) (fixedZ E-(fixedZ E)^2*u) U := by
  obtain ⟨ha,hb,_,hk,_,hz,hu,hne,ho⟩ := hi
  have hn := nonrational hne
  obtain ⟨T,ht,he,_⟩ := grid_maximum hn S
  rw [← he] at hf
  have h0 : Target (1-u) (fixedZ E-(fixedZ E)^2*u) S < gain S T := by
    rw [boxTarget] at hf
    linarith only [hf,show 0 ≤ allowance (height S (1-u) (fixedZ E-(fixedZ E)^2*u)) from le_max_left ..]
  obtain ⟨hin,hw⟩ := box_stable hn ho ht h0
  have ht' : admissible S (1-u) (fixedZ E-(fixedZ E)^2*u) T := fun p hp v => (ht p hp v).1
  have hh := cover_height_fourteen ha hb.le e hk hz hu
  have hl := cover_height_strong ha e hk hz hu
  rw [height_eq S ho] at hl
  refine ⟨T,⟨ht,he,hin,spent_bound hn ho ht' (fun p hp v => (ht p hp v).2.1)
    (hh.trans (by norm_num)) h0,necessary_lines ha hn ho ht' hl hf,?_⟩,hw⟩
  intro L hc
  rw [boxTarget,Target] at hf
  linarith only [hf,sum_mixed hn ht' hc]

theorem core_iff : BoxComparison ↔ CoreComparison := by
  constructor
  · intro q a E _ _ _ e u S hi
    dsimp only
    intro _ _ _ _ T ht
    rw [ht.2.1]
    exact q a E e u S hi
  · intro q a E _ _ _ e u S hi
    dsimp only
    by_contra! hf
    obtain ⟨T,ht,_⟩ := core_of_failure hi hf
    obtain ⟨ha,hb,hs,hk,hm,hz,hu,hn,ho⟩ := hi
    have hl := cover_height_strong ha e hk hz hu
    have hh := cover_height_fourteen ha hb.le e hk hz hu
    rw [height_eq S ho] at hl hh
    have h60 := Real.log_le_log (by positivity : (0:ℝ) < 2^60) (by exact_mod_cast ha : (2:ℝ)^60 ≤ a)
    rw [Real.log_pow] at h60
    push_cast at h60
    rw [← ht.2.1] at hf
    refine hf.not_ge (q a E e u S ⟨ha,hb,hs,hk,hm,hz,hu,hn,ho⟩
      (cover_degree_le hk hz) (cover_degree hz hu) ?_ hh T ht)
    linarith only [hl,h60,Real.log_two_gt_d9,Spectral93.log_three.1]

end
end Global366

#print Global366.CoreComparison
#print axioms Global366.necessary_lines
#print axioms Global366.core_of_failure
#print axioms Global366.core_iff
