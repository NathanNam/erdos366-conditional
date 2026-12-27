import RealGain

/-! Integrated local pivot identity at cutoff 192. No global comparison,
quotient length, packet construction or arithmetic scan is assumed here. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {σ : Fin e ≃ Fontaine.Branch p K}
variable {ι : Type} [Fintype ι] (I : ι → Input F K σ d) (c : ℝ → ι) (w : ℝ)

def delta (p : Nat.Primes) (K : Type) [Field K] [NumberField K] (e : ℕ) :=
  disc p K / e

structure Integrated (n : ℕ) : Prop where
  sign : ∀ u, 1 ≤ u → 0 ≤ shift p w u
  units : ∀ u, shift p w u * Real.log p.val = u*w
  good : Good p (A₁ I c w) ∧ Good p (Aₙ I c w n) ∧ Good p (S₁ I c w) ∧ Good p (Sₙ I c w n)
  primitive : Good p (primitiveA I c w) ∧ Good p (correction I c)
  rankTwo : vol p (A₁ I c w) - Cprime p/2 = G I c w + vol p (correction I c)
  changeBase : vol p (S₁ I c w) / e = vol p (A₁ I c w) + delta p K e/2*(12/5)
  changePower : vol p (Sₙ I c w n) / e = vol p (Aₙ I c w n) + delta p K e/2*squareIntegral n
  symmetricA : vol p (Aₙ I c w n) = Orders.J n * (vol p (A₁ I c w) - Cprime p/2) +
      (n+1:ℝ)*(n:ℝ)^2*Fixed.localContact p
  symmetricS : vol p (Sₙ I c w n) = Orders.J n * (vol p (S₁ I c w) - vol p (branchLow F K σ)/2)
      + (n+1:ℝ)*vol p (branchHigh F K σ n)
  combined : vol p (Sₙ I c w n) / e =
      Orders.J n * (G I c w + vol p (correction I c)) +
      (n+1:ℝ)*(n:ℝ)^2*Fixed.localContact p + delta p K e/2*squareIntegral n

theorem integrated (hc : ∀ j, MeasurableSet (c ⁻¹' {j})) (hw : 0 ≤ w)
    (he : Even n) (hd : max 2 (3*n) ≤ d) : Integrated I c w n := by
  have hpos := (degree_pos σ).ne'
  have hl : vol p (S₁ I c w) / e = vol p (A₁ I c w) + delta p K e/2*(12/5) := by
    rw [integratedBase I c w hc he hd,delta]
    field_simp
  have hh : vol p (Sₙ I c w n) / e = vol p (Aₙ I c w n) + delta p K e/2*squareIntegral n := by
    rw [integratedPower I c w hc he hd,delta]
    field_simp
  refine ⟨fun _ hu => shift_nonneg p hw hu,shift_units p w,all_good I c w hc he hd,
    ⟨primitive_good I c w hc,correction_good I c hc⟩,rank_two I c w hc,
    hl,hh,integratedA I c w hc he hd,integratedS I c w hc he hd,?_⟩
  rw [hh,integratedA I c w hc he hd,rank_two I c w hc]

/-- Start with determinant-one rational polynomial rows on each cell.
The quotient by the number of embeddings is a normalization of S pivots. -/
theorem real_w9_w10 (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) (c : ℝ → ι) (hc : ∀ j, MeasurableSet (c ⁻¹' {j}))
    (s : ι → Fin 8 → ℂ_[p]) (hs : ∀ j, DefinedOver K (s j)) (Q : ι → Fin 8 → Quad ℚ[X])
    (hdet : ∀ j i, aeval (s j i) (Q j i).det = 1) (n : ℕ) (he : Even n) :
    ∃ I : ι → Input F K σ (max 2 (3*n)),
      (∀ j, (I j).generator = s j ∧ (I j).polynomials = Q j) ∧
      ∀ w : ℝ, 0 ≤ w → Integrated I c w n := by
  choose Y hY using fun j => input_exists F K σ (s j) (hs j) (Q j) (hdet j) (max 2 (3*n))
  exact ⟨Y,hY,fun w hw => integrated _ _ _ hc hw he le_rfl⟩

end
end Global366.RealLocal

#check Global366.RealLocal.Integrated.combined
#print axioms Global366.RealLocal.integrated
#check Global366.RealLocal.real_w9_w10
#print axioms Global366.RealLocal.real_w9_w10
