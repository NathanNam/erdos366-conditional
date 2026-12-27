import RealNormalize

/-! Integrate the primitive readings and the representative term separately. -/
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

def primitiveA (u : ℝ) :=
  let X := (I (c u)).model
  primitiveList X (basic X (pattern p u)) (shift p w u)

def correction (u : ℝ) := rowTerm (I (c u)).model u

def G := vol p (primitiveA I c w) - Cprime p/2

omit [Fintype ι] in
theorem correction_log (u : ℝ) :
    Real.log p.val * correction I c u =
      ∑ i : Fin 8, 1/(p.val:ℝ)^i.val * (levels p u i:ℝ) *
        (-Real.log (max ‖aeval ((I (c u)).generator i) ((I (c u)).polynomials i).a‖
          ‖aeval ((I (c u)).generator i) ((I (c u)).polynomials i).b‖)) := by
  unfold correction rowTerm
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (Real.log _),mul_assoc,coordinate_ord]

omit [Fintype ι] in
theorem primitive_point {u : ℝ} (hu : 1 ≤ u) :
    A₁ I c w u = primitiveA I c w u + correction I c u := by
  simp only [primitiveA,primitive_eq,A₁,baseA,correction,adjust_basic _ hu,sub_add_cancel]

variable (hc : ∀ j, MeasurableSet (c ⁻¹' {j}))
include hc

theorem primitive_good : Good p (primitiveA I c w) := by
  refine good_cells c hc (fun j u => primitiveList (I j).model
    (basic (I j).model (pattern p u)) (shift p w u)) ?_
  intro j
  refine good_real p (fun a => primitiveList (I j).model (basic (I j).model a)) ?_
    (w / Real.log p.val)
  intro a
  rw [primitive_eq]
  exact (listA_lip _ _).continuous.sub continuous_const

theorem correction_good : Good p (correction I c) := by
  refine good_cells c hc (fun j => rowTerm (I j).model) ?_
  intro j
  exact good_const p (fun a => ∑ i : Fin 8,
    1/(p.val:ℝ)^i.val * (a.1 i:ℝ) * ord p (coordinate (I j).model i))

theorem rank_two :
    vol p (A₁ I c w) - Cprime p/2 = G I c w + vol p (correction I c) := by
  have h : avg p (A₁ I c w) = _ := avg_linear 1 1 (primitive_good I c w hc)
    (correction_good I c hc) (fun u hu => by simpa only [one_mul] using primitive_point I c w hu)
  unfold G vol
  rw [h]
  ring
end
end Global366.RealLocal

#print axioms Global366.RealLocal.correction_log
#print axioms Global366.RealLocal.rank_two
