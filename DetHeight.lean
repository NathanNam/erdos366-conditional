import Bridge366
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-! Determinant estimate for one rational flag over an arbitrary number field.
The weighted product formula uses every finite place and all embeddings
into the complex numbers, with normalized local degrees. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E : Type} [Field E] [NumberField E]

def detAt (a : Flag) (x y : E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight *
    (logSize p v x y - Real.log (v.val.abv ((a.i:E)*y-a.j*x)))

theorem det_ne (a : Flag) {x y : E} (h : Nonrational x y) : (a.i:E)*y-a.j*x ≠ 0 := by
  intro hd
  by_cases hj : (a.j:E) = 0
  · have hi := (mul_eq_zero.mp (by simpa [hj] using hd : (a.i:E)*y=0)).resolve_right h.1
    have he := a.det_cast (K:=E)
    simp [hi,hj] at he
  apply h.2 ((a.i:ℚ) / a.j)
  push_cast
  field_simp
  linear_combination -hd

private theorem finitePlaceSum (f : Place E → ℝ) (hf : Function.HasFiniteSupport f) :
    HasSum (fun p : Nat.Primes => ∑ v : PPlace E p.val, v.place.weight * f v.place)
      ((∑ᶠ v : Place E, v.weight * f v) -
        (∑ τ : E →ₐ[ℚ] ℂ, f (.inf (.mk τ.toRingHom))) / (Module.finrank ℚ E : ℝ)) := by
  let g := fun v : Place E => v.weight * f v
  let A (b : Option Nat.Primes) := ∑ᶠ v : Place E, if v.base = b then g v else 0
  have hg : Function.HasFiniteSupport g := hf.mul_right Place.weight
  have ha : Function.HasFiniteSupport (A ∘ some) :=
    (hasFiniteSupport_fiber Place.base hg).comp_of_injective (Option.some_injective _)
  have h0 : A none = (∑ τ : E →ₐ[ℚ] ℂ, f (.inf (.mk τ.toRingHom))) /
      (Module.finrank ℚ E : ℝ) := by
    unfold A g
    rw [← Emb.expect_place none f, Finset.expect_eq_sum_div_card, Finset.card_univ,
      NumberField.Embeddings.card]
    exact congrArg (· / (Module.finrank ℚ E : ℝ))
      (Equiv.sum_comp (RingHom.equivRatAlgHom E ℂ)
        (fun τ : E →ₐ[ℚ] ℂ => f (.inf (.mk τ.toRingHom))))
  have h1 (p : Nat.Primes) : A (some p) =
      ∑ v : PPlace E p.val, v.place.weight * f v.place := by
    let i : PPlace E p.val → Place E := PPlace.place
    have hi : Function.Injective i := fun _ _ e => Subtype.ext (Place.fin_injective e)
    have he (v : Place E) : v ∈ Set.range i ↔ v.base = some p := by
      constructor
      · rintro ⟨w,rfl⟩
        exact congrArg some (Subtype.ext w.property)
      · cases v with
        | inf => simp
        | fin v =>
          intro hv
          exact ⟨⟨v,congrArg Subtype.val (Option.some.inj hv)⟩, rfl⟩
    change A (some p) = ∑ v, g (i v)
    rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range hi, finsum_mem_def]
    apply finsum_congr
    intro v
    simp only [Set.indicator,he]
  have ht : ∑ᶠ v, g v = A none + ∑ᶠ p, A (some p) :=
    (finsum_fiber Place.base hg).symm.trans (finsum_option ha)
  rw [← h0, show (∑ᶠ v, v.weight * f v) = (∑ᶠ v, g v) from rfl, ht, add_sub_cancel_left]
  simpa only [Function.comp_def,h1] using hasSum_finsum ha

theorem summable_heightAt {x y : E} (h : Nonrational x y) : Summable (heightAt x y) := by
  have hf : Function.HasFiniteSupport (fun v : Place E => Real.log (max (v.abv x) (v.abv y))) := by
    apply (Filter.eventually_cofinite (p := fun v : Place E =>
      Real.log (max (v.abv x) (v.abv y)) = 0)).mp
    filter_upwards [Place.eventually_le_one x, Place.eventually_one h.1] with v hx hy
    rw [hy,max_eq_right hx,Real.log_one]
  exact (finitePlaceSum _ hf).summable

/-- Lagrange identity for the determinant-one hexagonal metric. -/
theorem det_metric (a : Flag) (x y : ℂ) :
    ‖(a.i:ℂ)*y-a.j*x‖^2 ≤ a.normSq * ((‖x‖^2 + ‖y‖^2 + ‖x+y‖^2) / Real.sqrt 3) := by
  unfold Flag.normSq
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num), le_div_iff₀ (by norm_num)]
  have he : ((a.i:ℝ)^2 + (a.j:ℝ)^2 + ((a.i:ℝ)+a.j)^2) *
      (‖x‖^2 + ‖y‖^2 + ‖x+y‖^2) = ‖(a.i:ℂ)*y-a.j*x‖^2 * 3 +
      ‖(((2*(a.i:ℝ)+a.j):ℝ):ℂ)*x + ((((a.i:ℝ)+2*a.j):ℝ):ℂ)*y‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      Complex.sub_im,Complex.intCast_re,Complex.intCast_im]
    ring
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem log_det_metric (a : Flag) {x y : ℂ} (hd : (a.i:ℂ)*y-a.j*x ≠ 0) :
    Real.log ‖(a.i:ℂ)*y-a.j*x‖ ≤
      flagHeight a + Real.log (Real.sqrt ((‖x‖^2 + ‖y‖^2 + ‖x+y‖^2) / Real.sqrt 3)) := by
  have H := det_metric a x y
  have hpos := norm_pos_iff.mpr hd
  have ha : 0 < a.normSq := zero_lt_one.trans a.normSq_gt_one
  have hp := pos_of_mul_pos_right ((pow_pos hpos 2).trans_le H) ha.le
  have hl := Real.log_le_log (pow_pos hpos 2) H
  rw [Real.log_mul ha.ne' hp.ne', Real.log_pow] at hl
  rw [flagHeight,Real.log_sqrt ha.le,Real.log_sqrt hp.le]
  norm_num at hl
  linarith

theorem det_arch (a : Flag) {x y : E} (h : Nonrational x y) :
    (∑ τ : E →ₐ[ℚ] ℂ, Real.log ‖τ ((a.i:E)*y-a.j*x)‖) / (Module.finrank ℚ E : ℝ)
      ≤ flagHeight a + archMean x y := by
  have ha (τ : E →ₐ[ℚ] ℂ) :
      Real.log ‖τ ((a.i:E)*y-a.j*x)‖ ≤ flagHeight a +
        Real.log (Real.sqrt ((‖τ x‖^2 + ‖τ y‖^2 + ‖τ x+τ y‖^2) / Real.sqrt 3)) := by
    have ht := (map_ne_zero_iff τ τ.injective).mpr (det_ne a h)
    simp only [map_sub,map_mul,map_intCast] at ht ⊢
    exact log_det_metric a ht
  have hn : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have H := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun τ _ => ha τ)) hn.le
  rw [sum_add_distrib,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hn.ne'] at H
  exact H

/-- The absolute product formula, in the weights used by the finite-place tests. -/
theorem hasSum_finite_log (z : E) :
    HasSum (fun p : Nat.Primes => ∑ v : PPlace E p.val,
      v.place.weight * Real.log (v.val.abv z))
      (-((∑ τ : E →ₐ[ℚ] ℂ, Real.log ‖τ z‖) / (Module.finrank ℚ E : ℝ))) := by
  have h := finitePlaceSum _ (Place.hasFiniteSupport_log z)
  rw [Place.product_formula,zero_sub] at h
  exact h

/-- The entire finite determinant loss is bounded by the sum of the
heights of the integral flag and the nonrational point. -/
theorem detHeight (a : Flag) {x y : E} (h : Nonrational x y) :
    Summable (detAt a x y) ∧ (∑' p, detAt a x y p) ≤ flagHeight a + projective x y := by
  have hf := (summable_heightAt h).hasSum.sub (hasSum_finite_log ((a.i:E)*y-a.j*x))
  have he : detAt a x y = (fun p : Nat.Primes => heightAt x y p -
      ∑ v : PPlace E p.val, v.place.weight * Real.log (v.val.abv ((a.i:E)*y-a.j*x))) := by
    funext p
    simp only [detAt,heightAt,mul_sub,sum_sub_distrib]
  rw [he]
  refine ⟨hf.summable, ?_⟩
  rw [hf.tsum_eq, projective]
  linarith only [det_arch a h]

end
end Global366
#print axioms Global366.det_ne
#print axioms Global366.summable_heightAt
#print axioms Global366.det_metric
#print axioms Global366.log_det_metric
#print axioms Global366.det_arch
#print axioms Global366.hasSum_finite_log
#print axioms Global366.detHeight
