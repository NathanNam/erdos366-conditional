import GainShear
import GainOrtho
import GainInfinity
import GainFlags

/-! Work in orthonormal coordinates adapted to a determinant-one pair.
Sum the infima over the explicit symmetric tensor representatives.
The result is independent of all companion shears, even if each
frequency and each embedding uses its own companion. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {v : PPlace K p.val} {t : Test p} {T : Family K} {n e : ℕ}

open MeasureTheory

theorem hex_distance (a b c d : ℂ) (h : a*d-b*c=1) (n : ℕ) :
    ∃ z u₁ u₂ v₁ v₂ : ℂ, Adapted (hexA a b) (hexB b) (hexA c d) (hexB d)
      (hexNorm a b) z u₁ u₂ v₁ v₂ ∧
    ∀ i ≤ n, logDistance n (hexNorm a b) z i = gs n (Real.log (hexNorm a b)) i := by
  obtain ⟨z,u₁,u₂,v₁,v₂,H⟩ := hex_adapted a b c d h
  exact ⟨z,u₁,u₂,v₁,v₂,H,fun _ hi => logDistance_eq hi H.pos z⟩

def metricLevels (n a t : ℕ) (x : ℝ) (z : ℂ) :=
  ∑ b ∈ range (3*n), ∑ i ∈ range (n+1),
    if b+1 ≤ Orders.order n a t i then logDistance n (Real.exp x) z i else 0

theorem metricLevels_eq (n a t : ℕ) (x : ℝ) (z : ℂ) :
    metricLevels n a t x z = levelsLog n a t x := by
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i hi
  rw [logDistance_eq (Nat.le_of_lt_succ (mem_range.mp hi)) (Real.exp_pos x),Real.log_exp]

abbrev Shears (K : Type) [Field K] [NumberField K] :=
  ℝ → (K ≃ₐ[ℚ] K) → (K →ₐ[ℚ] ℂ) → ℂ

def metricInfinity (x y : K) (n : ℕ) (z : Shears K) :=
  ∫ u in Set.Ico (1:ℝ) 192,
    (∑ g : K ≃ₐ[ℚ] K, (∑ τ : K →ₐ[ℚ] ℂ,
      metricLevels n (orderAt (1/u)) (Trace.cut 192 u).toNat
        (archLog (g.symm x) (g.symm y) τ) (z u g τ)) / (Module.finrank ℚ K : ℝ))/u^2

omit [IsGalois ℚ K] in
theorem metricInfinity_eq (x y : K) (n : ℕ) (z : Shears K) :
    metricInfinity x y n z = infinity x y n := by
  simp only [metricInfinity,metricLevels_eq,infinity,piece,archAvg]

def metricFlags (T : Family K) (n : ℕ) (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight * ∑ i ∈ range (n+1),
    let t := T p v
    let z := projectZ (hexA t.f.i t.f.j) (hexB t.f.j) (hexA t.f.k t.f.l) (hexB t.f.l)
    (t.w * Real.log p.val) * ((i:ℝ)-n/2) * logDistance n (Real.exp (flagHeight t.f)) z i

omit [IsGalois ℚ K] in
theorem metricFlags_eq (T : Family K) (n : ℕ) :
    metricFlags T n = flags T n := by
  funext p
  apply sum_congr rfl
  intro v _
  apply congrArg (v.place.weight * ·)
  unfold flagSum
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [logDistance_eq (Nat.le_of_lt_succ (mem_range.mp hi)) (Real.exp_pos _),Real.log_exp]

end
end Global366.GainLink
#print axioms Global366.GainLink.hex_distance
#print axioms Global366.GainLink.metricLevels_eq
#print axioms Global366.GainLink.metricInfinity_eq
#print axioms Global366.GainLink.metricFlags_eq
