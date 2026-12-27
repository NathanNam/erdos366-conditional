import EnergyFrame
import EnergyMesh
import EnergyWindow

/-! A packet for the one-mark application. Its numerical data are
computed from a single presentation, with no arbitrary energy,
determinant, or share fields. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {x y : K} {T : Family K}

abbrev Marks (K P L : Type) [Field K] [NumberField K] := P → L → Aut K → ℝ → Prop

def indicator (a : Marks K P L) (j : P) (l : L) : Profile (Aut K) :=
  fun g u => if a j l g u then 1 else 0
def counts (a : Marks K P L) (j : P) : Profile (Aut K) :=
  fun g u => ∑ l, indicator a j l g u

omit [IsGalois ℚ K] [Fintype P] in
theorem counts_step {D : Mesh} (a : Marks K P L) (j : P)
    (ha : ∀ l, D.Step (indicator a j l)) : D.Step (counts a j) := by
  refine ⟨D.positive,D.increasing,?_,?_⟩
  · intro g m hm t ht
    exact sum_congr rfl fun l _ => (ha l).on_cell g m hm t ht
  · intro g t ht hz
    exact sum_eq_zero fun l _ => (ha l).off_grid g t ht hz

structure Presentation (x y : K) (P S L : Type) [Fintype P] [Fintype S] [Fintype L] (n : ℕ) where
  mesh : Mesh
  someRows : 1 ≤ Fintype.card P
  twoLeaves : 2 ≤ Fintype.card L
  depth : L → ℕ
  positive : ∀ l, 0 < depth l
  kraft : (∑ l, ((2:ℝ)^depth l)⁻¹) = 1
  marked : Marks K P L
  scalar : S → Profile (Aut K)
  leafStep : ∀ j l, mesh.Step (indicator marked j l)
  scalarStep : ∀ k, mesh.Step (scalar k)
  rows : RowSystem K P S n (counts marked) scalar
  form : Triangular rows x y
  logInt : rows.IntegrableLogdet
  Λ : ℝ
  bound : OperatorBound rows Λ

namespace Presentation
variable (d : Presentation x y P S L n)
def data : Data (Aut K) P S L where
  marked := d.marked
  scalar := d.scalar
  share l := ((2:ℝ)^d.depth l)⁻¹
  A := d.mesh.A
  C := d.mesh.C
  logdet := d.rows.logdet
  Λ := d.Λ

omit [IsGalois ℚ K] in
theorem step (j : P) : d.mesh.Step (counts d.marked j) :=
  counts_step d.marked j (d.leafStep j)

theorem mass : MassConditions d.data n :=
  ⟨d.rows.balanced,fun j => Mesh.finite (d.step j),fun k => Mesh.finite (d.scalarStep k)⟩

theorem energy_value (a : Profile (Aut K)) :
    GainLink.Packet.energy d.data (Module.finrank ℚ K) (fieldDisc K) a = d.mesh.value a := rfl

theorem leaves (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ) (j : P) (l : L) :
    d.data.A (leaf d.data j l) =
      sourceA d.mesh.N d.mesh.z (indicator d.marked j l) -
        Real.log (2 * Real.pi * Real.exp 1)/2 * R2 (indicator d.marked j l) :=
  archGrid_source hi (d.leafStep j l)

theorem contact_ok (j : P) :
    Summable (fullContactPrime (d.mesh.z 0) d.mesh.M (packet d.data j)) :=
  full_summable (d.step j) d.mesh.positive d.mesh.M

theorem alpha (l : L) : 0 < d.data.share l ∧ d.data.share l ≤ 1/2 := by
  change 0 < ((2:ℝ)^d.depth l)⁻¹ ∧ ((2:ℝ)^d.depth l)⁻¹ ≤ 1/2
  refine ⟨by positivity,?_⟩
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ d.depth l from d.positive l)

end Presentation
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Presentation.mass
#print axioms Global366.SlotEnergy.Presentation.energy_value
#print axioms Global366.SlotEnergy.Presentation.leaves
#print axioms Global366.SlotEnergy.Presentation.contact_ok
#print axioms Global366.SlotEnergy.Presentation.alpha
