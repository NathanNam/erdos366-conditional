import EnergyPresentation

/-! Sum over the actual places before separating scalar and symmetric
blocks. The scalar sum uses the full contact with the presentation's mesh. -/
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

namespace Presentation
variable (d : Presentation x y P S L n) (Y : System K (Module.finrank ℚ K) n)

def volumePrime (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight *
    (vol p (Sₙ (Y p v).rows (Y p v).cell (Y p v).weight n) +
     ∑ k, fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar k))

theorem volumePrime_eq (p : Nat.Primes) :
    d.volumePrime Y p =
      (Module.finrank ℚ K : ℝ) * placesPower Y p +
      ∑ k, fullContactPrime (d.mesh.z 0) d.mesh.M (d.scalar k) p := by
  have he : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  unfold volumePrime placesPower fullContactPrime
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun k (v : PPlace K p.val) =>
    v.place.weight * fullContactAt (d.mesh.z 0) d.mesh.M v (d.scalar k)),mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [powerAt,mul_add,mul_sum,mul_left_comm,mul_div_cancel₀ _ he]

theorem scalar_sum (s : Finset S) :
    HasSum (fun p => ∑ k ∈ s, fullContactPrime (d.mesh.z 0) d.mesh.M (d.scalar k) p)
      (∑ k ∈ s, d.mesh.C (d.scalar k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [sum_insert hk]
    exact (full_summable (d.scalarStep k) d.mesh.positive d.mesh.M).hasSum.add ih

theorem volume_sum (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (he : Even n) :
    HasSum (d.volumePrime Y) (lhs Y + scalarContact d.data) := by
  rw [funext (d.volumePrime_eq Y)]
  exact ((power_hasSum Y h ht hy he).summable.hasSum.mul_left _).add (d.scalar_sum univ)

end Presentation
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Presentation.volumePrime_eq
#print axioms Global366.SlotEnergy.Presentation.scalar_sum
#print axioms Global366.SlotEnergy.Presentation.volume_sum
