import RealOrder
import RealCoefficients

/-! Rows can change on any finite measurable partition, independently
of the order and trace profiles. The field and branch enumeration stay fixed. -/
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
variable (R : Constants K σ s Q) (X : Model F s Q d)

open MeasureTheory

theorem good_cells {ι : Type} [Fintype ι] (c : ℝ → ι)
    (hc : ∀ j, MeasurableSet (c ⁻¹' {j})) (f : ι → ℝ → ℝ)
    (hf : ∀ j, Good p (f j)) : Good p (fun u => f (c u) u) := by
  classical
  let g (j : ι) := (c ⁻¹' {j}).indicator (fun u => f j u/u^2)
  have h : (fun u => f (c u) u/u^2) = fun u => ∑ j, g j u := by
    funext u
    rw [sum_eq_single_of_mem (c u) (mem_univ _)]
    · exact (Set.indicator_of_mem (show u ∈ c ⁻¹' {c u} from rfl) (fun z => f (c u) z/z^2)).symm
    · intro j _ hj
      exact Set.indicator_of_notMem (show u ∉ c ⁻¹' {j} from Ne.symm hj) (fun z => f j z/z^2)
  unfold Good
  rw [h]
  exact integrable_finsetSum _ (f:=g) (fun j _ => Integrable.indicator (hf j) (hc j))

structure Input (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) (d : ℕ) where
  generator : Fin 8 → ℂ_[p]
  polynomials : Fin 8 → Quad ℚ[X]
  constants : Constants K σ generator polynomials
  model : Model F generator polynomials d

theorem input_exists (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) (s : Fin 8 → ℂ_[p]) (hs : DefinedOver K s)
    (Q : Fin 8 → Quad ℚ[X]) (hdet : ∀ i, aeval (s i) (Q i).det = 1) (d : ℕ) :
    ∃ I : Input F K σ d, I.generator = s ∧ I.polynomials = Q := by
  obtain ⟨R⟩ := constants_exist K σ s Q hs
  obtain ⟨_,Y,_,_⟩ := fixed_original F 0 le_rfl s (defined_algebraic hs) Q hdet
  exact ⟨⟨s,Q,R,Y d⟩,rfl,rfl⟩

/-- w is in logarithmic units. Only w ≥ 0 is used in the application. -/
def shift (p : Nat.Primes) (w u : ℝ) := u*(w/Real.log p.val)

theorem shift_units (p : Nat.Primes) (w u : ℝ) :
    shift p w u * Real.log p.val = u*w := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  rw [shift,mul_assoc,div_mul_cancel₀ _ (Real.log_pos hp).ne']

theorem shift_nonneg (p : Nat.Primes) {w u : ℝ} (hw : 0 ≤ w) (hu : 1 ≤ u) :
    0 ≤ shift p w u :=
  mul_nonneg (zero_le_one.trans hu) (div_nonneg hw
    (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)))

variable {ι : Type} [Fintype ι] (I : ι → Input F K σ d) (c : ℝ → ι) (w : ℝ)
def A₁ (u : ℝ) := baseA (I (c u)).model u (shift p w u)
def Aₙ (n : ℕ) (u : ℝ) := powerA (I (c u)).model n u (shift p w u)
def S₁ (u : ℝ) := baseS (I (c u)).constants (I (c u)).model u (shift p w u)
def Sₙ (n : ℕ) (u : ℝ) := powerS (I (c u)).constants (I (c u)).model n u (shift p w u)

theorem all_good (hc : ∀ j, MeasurableSet (c ⁻¹' {j})) (he : Even n)
    (hd : max 2 (3*n) ≤ d) :
    Good p (A₁ I c w) ∧ Good p (Aₙ I c w n) ∧ Good p (S₁ I c w) ∧ Good p (Sₙ I c w n) := by
  have ha := (le_max_left ..).trans hd
  have hb := (le_max_right ..).trans hd
  refine ⟨?_,?_,?_,?_⟩
  · exact good_cells c hc (fun j u => baseA (I j).model u (shift p w u)) fun j =>
      good_real p (fun a => listA (I j).model (basic (I j).model a))
        (fun _ => (listA_lip _ _).continuous) _
  · exact good_cells c hc (fun j u => powerA (I j).model n u (shift p w u)) fun j =>
      good_real p (fun a => listA (I j).model (power (I j).model n a))
        (fun _ => (listA_lip _ _).continuous) _
  · exact good_cells c hc (fun j u => baseS (I j).constants (I j).model u (shift p w u)) fun j =>
      good_real p (fun a => listS (I j).constants (I j).model (basic (I j).model a))
        (fun a => (listS_lip _ _ _ (fun i => (basic_depth (I j).model a i).trans ha)).continuous) _
  · exact good_cells c hc (fun j u => powerS (I j).constants (I j).model n u (shift p w u)) fun j =>
      good_real p (fun a => listS (I j).constants (I j).model (power (I j).model n a))
        (fun a => (listS_lip _ _ _ (fun i => (power_depth (I j).model he a i).trans hb)).continuous) _

end
end Global366.RealLocal

#print axioms Global366.RealLocal.input_exists
#print axioms Global366.RealLocal.all_good
