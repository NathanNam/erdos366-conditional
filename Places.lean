import Degrees
import Transfer
import RealModel
import FontaineFlags93

/-! A local statement for a single row in a number field. We keep the
actual Witt model and choose a new enumeration separately at each place. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}


def Chart (p : Nat.Primes) (x y : ℂ_[p]) (f : Flag) (s A : ℂ_[p]) : Prop :=
  A ≠ 0 ∧ VBound p.val s 0 ∧ A*(f.i+s*f.k)=x ∧ A*(f.j+s*f.l)=y

def Local (p : Nat.Primes) (x y : ℂ_[p]) (b : ℝ) : Prop :=
  ∃ (f : Flag) (s A : ℂ_[p]) (d : ℝ), Chart p x y f s A ∧ VExact p.val A d ∧
    Tests (prism p) s ((4/3) * (f.form:ℝ)^2) (b-2*d)

def Free (p : Nat.Primes) (x y : ℂ_[p]) : Prop :=
  ∃ (f : Flag) (s A : ℂ_[p]), Chart p x y f s A ∧ VExact p.val A 0 ∧
    VBound p.val ((prism p).D s) 0

theorem chart_content {x y s A : ℂ_[p]} {f : Flag} (h : Chart p x y f s A) :
    max ‖x‖ ‖y‖ = ‖A‖ := by
  rw [← h.2.2.1,← h.2.2.2,norm_mul,norm_mul,← mul_max_of_nonneg _ _ (norm_nonneg _),
    f.primitive h.2.1,mul_one]

theorem local_row {ζ u : ℂ_[p]} {b : ℝ} (h : Row (prism p) ζ u b) :
    Local p (1-u) (ζ-ζ^2*u) b := by
  obtain ⟨f,d,hd,hs,hb⟩ := h
  exact ⟨f,_,_,d,⟨hd.ne,hs,f.representative hd⟩,hd,hb⟩

theorem free_row {ζ u : ℂ_[p]} (h : ∃ f : Flag, VExact p.val (f.first ζ u) 0 ∧
    Integral (prism p) (f.chart ζ u)) : Free p (1-u) (ζ-ζ^2*u) := by
  obtain ⟨f,he,hs,hD⟩ := h
  exact ⟨f,_,_,⟨he.ne,hs,f.representative he⟩,he,hD⟩

variable (e : E →ₐ[ℚ] ℂ) (P : Polynomial ℤ) (U : ι → E)
    (hR : ∀ z : ℂ, Read366.evalInt z P = ∏ i, (z-e (U i)))
    (Z : E) (hz : Z^2+Z+1=0)

include hR hz in
theorem local_list (p : Nat.Primes) (v : PPlace E p.val) {b : ℝ} (h : Inside ι P p b) :
    ∃ t : ι → ℝ, (∀ i, Local p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) (t i)) ∧
      (Fintype.card ι : ℝ)*b ≤ ∑ i, t i := by
  let σ := atPlace p v
  have hζ : σ Z ^ 2 + σ Z + 1 = 0 := by simpa using congrArg σ hz
  obtain ⟨T,r,hT,ht,hs⟩ := h (prism p) (σ Z) hζ
  obtain ⟨π,hπ⟩ := transfer e σ P U hR T hT
  refine ⟨fun i => r (π i),fun i => ?_,?_⟩
  · change Local p (σ (1-U i)) (σ (Z-Z^2*U i)) _
    rw [map_sub,map_one,map_sub,map_mul,map_pow,hπ]
    exact local_row (ht (π i))
  · rwa [Equiv.sum_comp π r]

include hR hz in
theorem off_list (p : Nat.Primes) (v : PPlace E p.val) (h : Outside ι P p) (i : ι) :
    Free p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) := by
  let σ := atPlace p v
  have hζ : σ Z ^ 2 + σ Z + 1 = 0 := by simpa using congrArg σ hz
  obtain ⟨T,hT,ht⟩ := h (prism p) (σ Z) hζ
  obtain ⟨π,hπ⟩ := transfer e σ P U hR T hT
  change Free p (σ (1-U i)) (σ (Z-Z^2*U i))
  rw [map_sub,map_one,map_sub,map_mul,map_pow,hπ]
  exact free_row (ht (π i))

abbrev Gains (E : Type) [Field E] [NumberField E] :=
  (p : Nat.Primes) → PPlace E p.val → ℝ

def combined (S : Finset Nat.Primes) (t : Gains E) :=
  ∑ p ∈ S, (∑ v : PPlace E p.val, v.place.weight * t p v) * Real.log p.val

theorem weighted_sum (S : Finset Nat.Primes) (b : Nat.Primes → ℝ) (t : ι → Gains E)
    (hl : ∀ p ∈ S, ∀ v : PPlace E p.val, (Fintype.card ι:ℝ)*b p ≤ ∑ i, t i p v) :
    (Fintype.card ι : ℝ)*(∑ p ∈ S, b p * Real.log p.val) ≤ ∑ i, combined S (t i) := by
  unfold combined
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_mul,← mul_assoc,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have ht := sum_le_sum (s:=univ) fun v _ =>
    mul_le_mul_of_nonneg_left (hl q hq v) (Place.weight_pos v.place).le
  rw [← sum_mul, sum_weights E q,one_mul] at ht
  simpa only [Finset.mul_sum] using ht

end
end Global366
#print axioms Global366.local_list
#print axioms Global366.off_list
#print axioms Global366.weighted_sum
