import GainList
import GainWords
import GainCurve
import GainBands

/-! At an interior point of a band, freeze its polynomial representative.
On the entire band the corresponding fixed list defines the same direct
curve. This argument allows the representative to depend on the point. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {e d : ℕ} {σ : Fin e ≃ Fontaine.Branch p K} {ι : Type}
  (I : ι → Input F K σ d) (c : ℝ → ι) {w : ℝ}

theorem units (p : Nat.Primes) (w r : ℝ) :
    shift p (w * Real.log p.val) (1/r) = w/r := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  rw [shift,mul_div_cancel_right₀ _ (Real.log_pos hp).ne',one_div,inv_mul_eq_div]

theorem on_band (h : ∀ j, ChartRow (I j).generator (I j).polynomials z)
    (hw : 0 ≤ w) (J : F.A → ℝ → Prop)
    (hj : J ∈ [J1 F z,J2 F z,J21 F z,J22 F z,J12 F z,J121 F z])
    (L : List (Fin 8)) (hmin : ∀ {U : F.A} (B : Link F z U),
      IsLeast {x | J U x} (pay B 0 L)) :
    BandEq F J w (primitiveA I c (w * Real.log p.val)) L := by
  intro a b ha hab r hr hr1 hl
  have hu := (one_le_div (ha.trans hr.1)).mpr hr1
  let j := c (1/r)
  let X := (I j).model
  change primitiveList X (basic X (pattern p (1/r))) (shift p (w * Real.log p.val) (1/r)) = _
  rw [choose_list X hu L hl,units]
  refine curve_of_cells F J _ (primitive_cont X _) hw ha hab ?_ (h j).small hj hr
  intro q hq U hU
  rw [primitive_spec X _ hq hU]
  exact hmin (actualLink X (h j) hU)

theorem on_zero (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hl : ∀ i, levels p (1/r) i = 0) (w : ℝ) :
    primitiveA I c w (1/r) = 0 := by
  have hu := (one_le_div hr).mpr hr1
  let X := (I (c (1/r))).model
  change primitiveList X (basic X (pattern p (1/r))) _ = _
  rw [choose_list X hu [] (fun i => (hl i).symm),List.map_nil,primitive_empty]

theorem primitive_direct [Fintype ι] (hc : ∀ j, MeasurableSet (c ⁻¹' {j}))
    (h : ∀ j, ChartRow (I j).generator (I j).polynomials z) (hw : 0 ≤ w) :
    avg p (primitiveA I c (w * Real.log p.val)) = direct F z w := by
  refine bands F z w _ (primitive_good I c _ hc) (fun r hr hr1 hl => on_zero I c r hr hr1 hl _) ?_ ?_ ?_ ?_ ?_ ?_
  · exact on_band I c h hw _ (by simp) _ (fun B => word1 B)
  · exact on_band I c h hw _ (by simp) _ (fun B => word2 B)
  · exact on_band I c h hw _ (by simp) _ (fun B => word21 B)
  · exact on_band I c h hw _ (by simp) _ (fun B => word22 B)
  · exact on_band I c h hw _ (by simp) _ (fun B => word12 B)
  · exact on_band I c h hw _ (by simp) _ (fun B => word121 B)
end
end Global366.GainLink
#print axioms Global366.GainLink.on_band
#print axioms Global366.GainLink.primitive_direct
