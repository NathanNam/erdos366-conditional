import BoxReduction
import CoverStepDegree
import CoverStepFlex
import DegreeOrbit
import DegreeFourteen
import SmallSupport

/-! A weaker comparison for the cover, with an explicit upper and lower
range for the parameter. There are no power conditions in the comparison.
The allowed error increases once the height exceeds 3.14. -/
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
variable {a : ℕ} {Z u : E} {S : Finset Nat.Primes} [IsGalois ℚ E]

def budget (a : ℕ) := max 0 (0.0102 * (Real.log a - 93 * Real.log 2))

theorem cover_budget (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hK : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (ho : Off S (1-u) (Z-Z^2*u)) :
    allowance (height S (1-u) (Z-Z^2*u)) ≤ budget a := by
  rw [← height_eq S ho,allowance,budget]
  apply max_le_max le_rfl
  have he : projective (1-u) (Z-Z^2*u) ≤ arch a 0 / 2 := by
    rw [← exact_cover_arch ha e hK hz hu]
    exact add_le_of_nonpos_right (tsum_nonpos (cover_finite hz hu))
  linarith only [he,arch_upper (b:=0) ha,Real.log_two_lt_d9,Spectral93.log_three.2]

def PrimeRange (S : Finset Nat.Primes) : Prop :=
  S.card ≤ 59 ∧ (∀ p ∈ S, p.val < 2^228) ∧
    (∑ p ∈ S, Real.log p.val) ≤ 266

def Instance (a : ℕ) (E : Type) [Field E] [NumberField E]
    (e : E →ₐ[ℚ] ℂ) (u : E) (S : Finset Nat.Primes) : Prop :=
  let Z := fixedZ E
  2^60 ≤ a ∧ a < 2^456 ∧ PrimeRange S ∧ InCoverField (-(a:ℤ)) E ∧
    u ∈ octet E (-(a:ℤ)) ∧ Z^2+Z+1=0 ∧ FullPoly ((-(a:ℤ):ℤ):E) u = 0 ∧
    Nonreal e (1-u) (Z-Z^2*u) ∧ Off S (1-u) (Z-Z^2*u)

def BoxComparison : Prop :=
  ∀ (a : ℕ) (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (u : E) (S : Finset Nat.Primes), Instance a E e u S →
    let x := 1-u
    let y := fixedZ E-(fixedZ E)^2*u
    boxSum S x y ≤ boxTarget S x y

theorem box_of_stable (w : StableComparison) : BoxComparison := by
  intro a E f n g e u S hd
  obtain ⟨_,_,_,_,_,_,_,hn,ho⟩ := hd
  obtain ⟨T,ht,he,_⟩ := grid_maximum (nonrational hn) S
  have h := point_of_W (Wcapped_iff.mp (stable_comparison_iff.mpr w))
    E e _ _ hn S ho T (fun p hp v => (ht p hp v).1)
  dsimp only
  rw [← he,boxTarget,Target,Asource_eq]
  unfold allowance
  linarith only [h,le_max_left (0:ℝ) (0.2448 * (height S (1-u) (fixedZ E-(fixedZ E)^2*u) - 3.14))]

theorem flex_of_box (q : BoxComparison) (ha : 2^60 ≤ a) (hb : a < 2^456)
    (hs : PrimeRange S) : FlexPoint (-(a:ℤ)) S (budget a) := by
  intro E _ _ _ e Z u hK hz hu hn ho T ht
  obtain ⟨v,hv,U,hw,he,hn',ho',ht',hg,hh⟩ := octet_transfer hz hu hn ho ht
  have hv' := q a E e v S ⟨ha,hb,hs,hK,hv,hw,he,hn',ho'⟩
  have h := box_control (nonrational hn') ho' ht' hs.2.2 (cover_degree_le hK hw)
    ((cover_height_fourteen ha hb.le e hK hw he).trans (by norm_num)) hv'
  have hc := cover_budget ha e hK hw he ho'
  unfold Target at h
  rw [hg,hh] at h
  rw [hh] at hc
  exact h.trans (add_le_add le_rfl hc)

end
end Global366

#print Global366.BoxComparison
#print axioms Global366.cover_budget
#print axioms Global366.box_of_stable
#print axioms Global366.flex_of_box
