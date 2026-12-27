import GainArchAvg

/-! Explicit unimodular orthonormal coordinates for the two archimedean rows.
The change from the hexagonal metric to the ordinary norm has determinant
one. In the resulting orthonormal frame the two rows are triangular. -/
namespace Global366.GainLink
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def twoNorm (a b : ℂ) := Real.sqrt (‖a‖^2 + ‖b‖^2)

def hexNorm (x y : ℂ) := Real.sqrt ((‖x‖^2 + ‖y‖^2 + ‖x+y‖^2)/Real.sqrt 3)

def hexScale := Real.sqrt (2 / Real.sqrt 3)
def hexA (x y : ℂ) := (hexScale:ℂ) * (x + y/2)
def hexB (y : ℂ) := y / (hexScale:ℂ)

theorem hexScale_pos : 0 < hexScale := by unfold hexScale; positivity
theorem hexScale_sq : hexScale^2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)

theorem hex_det (x y r s : ℂ) :
    hexA x y * hexB s - hexB y * hexA r s = x*s - y*r := by
  have ht : (hexScale:ℂ) ≠ 0 := by exact_mod_cast hexScale_pos.ne'
  unfold hexA hexB
  field_simp
  ring

theorem hex_norm (x y : ℂ) : twoNorm (hexA x y) (hexB y) = hexNorm x y := by
  have hh : 2 * ‖x+y/2‖^2 + 3/2 * ‖y‖^2 = ‖x‖^2 + ‖y‖^2 + ‖x+y‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← Complex.conj_mul',map_add,map_div₀,map_ofNat]
    ring
  unfold twoNorm hexNorm hexA hexB
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hexScale_pos.le,
    mul_pow,div_pow,hexScale_sq,← hh]
  congr 1
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination ‖y‖^2 * hs

def projectZ (a b c d : ℂ) := (conj a*c + conj b*d)/(twoNorm a b:ℂ)

structure Adapted (a b c d : ℂ) (L : ℝ) (z u₁ u₂ v₁ v₂ : ℂ) : Prop where
  pos : 0 < L
  first_unit : twoNorm u₁ u₂ = 1
  second_unit : twoNorm v₁ v₂ = 1
  orthogonal : conj u₁ * v₁ + conj u₂ * v₂ = 0
  det : u₁*v₂ - u₂*v₁ = 1
  first : a = (L:ℂ)*u₁ ∧ b = (L:ℂ)*u₂
  second : c = z*u₁ + (L:ℂ)⁻¹*v₁ ∧ d = z*u₂ + (L:ℂ)⁻¹*v₂

/-- The two vectors give unique coordinates for every row. -/
theorem Adapted.coords {a b c d : ℂ} {L : ℝ} {z u₁ u₂ v₁ v₂ : ℂ}
    (h : Adapted a b c d L z u₁ u₂ v₁ v₂) (x y r s : ℂ) :
    (x = r*u₁ + s*v₁ ∧ y = r*u₂ + s*v₂) ↔
      (r = x*v₂ - y*v₁ ∧ s = u₁*y - u₂*x) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · linear_combination -r * h.det
    · linear_combination -s * h.det
  · rintro ⟨rfl,rfl⟩
    constructor
    · linear_combination -x * h.det
    · linear_combination -y * h.det

/-- Passing from frame coordinates to the original row preserves lengths. -/
theorem Adapted.isometry {a b c d : ℂ} {L : ℝ} {z u₁ u₂ v₁ v₂ : ℂ}
    (h : Adapted a b c d L z u₁ u₂ v₁ v₂) (r s : ℂ) :
    twoNorm (r*u₁ + s*v₁) (r*u₂ + s*v₂) = twoNorm r s := by
  have unit (x y : ℂ) (hu : twoNorm x y = 1) : conj x*x + conj y*y = 1 := by
    have hx : ‖x‖^2 + ‖y‖^2 = 1 := by
      rw [← Real.sq_sqrt (show 0 ≤ ‖x‖^2 + ‖y‖^2 by positivity),← twoNorm,hu,one_pow]
    rw [Complex.conj_mul',Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_add,hx,Complex.ofReal_one]
  have hv := congrArg conj h.orthogonal
  simp only [map_add,map_mul,starRingEnd_self_apply,map_zero] at hv
  unfold twoNorm
  congr 1
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.conj_mul',map_add,map_mul]
  linear_combination conj r*r * (unit _ _ h.first_unit) + conj s*s * (unit _ _ h.second_unit) +
    conj r*s * h.orthogonal + conj s*r * hv

theorem adapted (a b c d : ℂ) (h : a*d-b*c=1) :
    Adapted a b c d (twoNorm a b) (projectZ a b c d)
      (a/(twoNorm a b:ℂ)) (b/(twoNorm a b:ℂ))
      (-conj b/(twoNorm a b:ℂ)) (conj a/(twoNorm a b:ℂ)) := by
  let L := twoNorm a b
  have hL : 0 < L := by
    apply Real.sqrt_pos.2
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by intro hb; simp [ha,hb] at h
      positivity
    · positivity
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs : L^2 = ‖a‖^2 + ‖b‖^2 := Real.sq_sqrt (by positivity)
  have hc : conj a*a + conj b*b = (L:ℂ)^2 := by
    rw [← Complex.ofReal_pow,hs]
    push_cast
    rw [← Complex.conj_mul',← Complex.conj_mul']
  change Adapted a b c d L ((conj a*c + conj b*d)/(L:ℂ))
      (a/(L:ℂ)) (b/(L:ℂ)) (-conj b/(L:ℂ)) (conj a/(L:ℂ))
  refine ⟨hL,?_,?_,?_,?_,?_,?_⟩
  · rw [twoNorm,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le,
      div_pow,div_pow,← add_div,← hs,div_self (by positivity),Real.sqrt_one]
  · rw [twoNorm,norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le,norm_neg,
      Complex.norm_conj,Complex.norm_conj,div_pow,div_pow,← add_div,add_comm,← hs,
      div_self (by positivity),Real.sqrt_one]
  · rw [map_div₀,map_div₀,Complex.conj_ofReal]
    ring
  · field_simp
    linear_combination hc
  · exact ⟨(mul_div_cancel₀ _ hn).symm,(mul_div_cancel₀ _ hn).symm⟩
  · constructor
    · field_simp
      linear_combination -c*hc - conj b*h
    · field_simp
      linear_combination -d*hc + conj a*h

theorem hex_adapted (x y r s : ℂ) (h : x*s-y*r=1) :
    ∃ z u₁ u₂ v₁ v₂ : ℂ, Adapted (hexA x y) (hexB y) (hexA r s) (hexB s)
      (hexNorm x y) z u₁ u₂ v₁ v₂ := by
  have ha := adapted (hexA x y) (hexB y) (hexA r s) (hexB s) ((hex_det x y r s).trans h)
  rw [hex_norm] at ha
  exact ⟨_,_,_,_,_,ha⟩

theorem hex_log {K : Type} [Field K] [NumberField K] (x y : K) (τ : K →ₐ[ℚ] ℂ) :
    Real.log (twoNorm (hexA (τ x) (τ y)) (hexB (τ y))) = archLog x y τ := by
  rw [hex_norm]
  rfl

theorem flag_adapted (f : Fontaine93.Flag) :
    ∃ z u₁ u₂ v₁ v₂ : ℂ,
      Adapted (hexA f.i f.j) (hexB f.j) (hexA f.k f.l) (hexB f.l)
        (Real.exp (flagHeight f)) z u₁ u₂ v₁ v₂ := by
  obtain ⟨z,u₁,u₂,v₁,v₂,h⟩ := hex_adapted f.i f.j f.k f.l (f.det_cast (K:=ℂ))
  have hl : Real.log (hexNorm f.i f.j) = flagHeight f := by
    simpa only [archLog,map_intCast,hexNorm] using
      (archLog_flag (K:=ℚ) f (Algebra.ofId ℚ ℂ))
  rw [← hl,Real.exp_log h.pos]
  exact ⟨_,_,_,_,_,h⟩

end
end Global366.GainLink
#print axioms Global366.GainLink.hexScale_pos
#print axioms Global366.GainLink.hexScale_sq
#print axioms Global366.GainLink.hex_det
#print axioms Global366.GainLink.hex_norm
#print axioms Global366.GainLink.Adapted.coords
#print axioms Global366.GainLink.adapted
#print axioms Global366.GainLink.hex_adapted
#print axioms Global366.GainLink.hex_log
#print axioms Global366.GainLink.Adapted.isometry
#print axioms Global366.GainLink.flag_adapted
