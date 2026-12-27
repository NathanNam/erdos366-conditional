import Absolute
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-! Local degree normalization for actual embeddings of a number field.
The chosen representative at v uses the embedding into the algebraic
closure of ℚ_p. Counting all embeddings into its completion recovers the
local degree, including ramification. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E : Type} [Field E] [NumberField E] (p : Nat.Primes)

def atPlace (v : PPlace E p.val) : E →ₐ[ℚ] ℂ_[p] :=
  ((algebraMap (PadicAlgCl p.val) ℂ_[p]).comp v.embedding).toRatAlgHom

theorem norm_atPlace (v : PPlace E p.val) (x : E) :
    ‖atPlace p v x‖ = v.val.abv x := by
  change ‖(algebraMap (PadicAlgCl p.val) ℂ_[p]) (v.embedding x)‖ = _
  rw [← PadicComplex.coe_eq]
  simp

def placeOf (σ : E →ₐ[ℚ] ℂ_[p]) : PPlace E p.val :=
  PPlace.ofHom p.val σ.toRingHom

theorem norm_placeOf (σ : E →ₐ[ℚ] ℂ_[p]) (x : E) :
    ‖σ x‖ = (placeOf p σ).val.abv x := (PPlace.abv_ofHom _ σ.toRingHom x).symm

@[simp] theorem placeOf_atPlace (v : PPlace E p.val) : placeOf p (atPlace p v) = v :=
  (PPlace.ofHom_eq_iff _ _).mpr (norm_atPlace p v)

theorem placeOf_surjective : Function.Surjective (placeOf (E:=E) p) :=
  fun v => ⟨_,placeOf_atPlace p v⟩

theorem placeOf_eq_iff (σ τ : E →ₐ[ℚ] ℂ_[p]) :
    placeOf p σ = placeOf p τ ↔ ∀ x, ‖σ x‖ = ‖τ x‖ := by
  rw [placeOf, PPlace.ofHom_eq_iff]
  exact forall_congr' fun x => by rw [norm_placeOf p τ]; rfl

theorem fiber_degree (v : PPlace E p.val) :
    Nat.card {σ : E →ₐ[ℚ] ℂ_[p] // placeOf p σ = v} = v.val.deg := by
  rw [← v.card_fiber ℂ_[p]]
  exact Nat.card_congr (Equiv.subtypeEquiv (RingHom.equivRatAlgHom E ℂ_[p]).symm
    (fun _ => Iff.rfl))

theorem fiber_finrank (v : PPlace E p.val) :
    Nat.card {σ : E →ₐ[ℚ] ℂ_[p] // placeOf p σ = v} =
      Module.finrank ℚ_[p] v.place.Completion :=
  (fiber_degree p v).trans v.finrank.symm

theorem local_weight (v : PPlace E p.val) :
    v.place.weight = (Module.finrank ℚ_[p] v.place.Completion : ℝ) /
      (Module.finrank ℚ E : ℝ) := by
  rw [v.finrank,Place.weight,PPlace.deg_place]

theorem sum_local_degrees (E : Type) [Field E] [NumberField E] (p : Nat.Primes) :
    (∑ v : PPlace E p.val, Module.finrank ℚ_[p] v.place.Completion) =
      Module.finrank ℚ E := by
  have h := Fintype.sum_fiberwise' (placeOf (E:=E) p) (fun _ => (1:ℕ))
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,fiber_finrank] using h.trans
      (by simp [AlgHom.card] : (∑ _ : E →ₐ[ℚ] ℂ_[p], (1:ℕ)) = Module.finrank ℚ E)

theorem sum_by_place (f : PPlace E p.val → ℝ) :
    (∑ σ : E →ₐ[ℚ] ℂ_[p], f (placeOf p σ)) =
      ∑ v : PPlace E p.val, (v.val.deg : ℝ) * f v := by
  rw [← Fintype.sum_fiberwise' (placeOf p) f]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,fiber_degree,nsmul_eq_mul]

theorem average_by_place (f : PPlace E p.val → ℝ) :
    (∑ σ : E →ₐ[ℚ] ℂ_[p], f (placeOf p σ)) / (Fintype.card (E →ₐ[ℚ] ℂ_[p]) : ℝ) =
      ∑ v : PPlace E p.val, v.place.weight * f v := by
  rw [sum_by_place,AlgHom.card,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Place.weight,PPlace.deg_place]
  ring

theorem sum_weights (E : Type) [Field E] [NumberField E] (p : Nat.Primes) :
    (∑ v : PPlace E p.val, v.place.weight) = 1 := by
  have h := average_by_place (E:=E) p (fun _ => 1)
  have hp : (Module.finrank ℚ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,AlgHom.card,div_self hp]
    using h.symm

/-- Values depending only on the induced absolute value can be averaged
using one normalized representative per prime of E. -/
theorem average_atPlace (f : (E →ₐ[ℚ] ℂ_[p]) → ℝ)
    (hf : ∀ σ τ, (∀ x, ‖σ x‖ = ‖τ x‖) → f σ = f τ) :
    (∑ σ : E →ₐ[ℚ] ℂ_[p], f σ) / (Fintype.card (E →ₐ[ℚ] ℂ_[p]) : ℝ) =
      ∑ v : PPlace E p.val, v.place.weight * f (atPlace p v) := by
  rw [← average_by_place p (fun v => f (atPlace p v))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => hf _ _ ?_
  intro x
  rw [norm_atPlace,norm_placeOf p σ]

end
end Global366
#print axioms Global366.norm_atPlace
#print axioms Global366.placeOf_atPlace
#print axioms Global366.placeOf_eq_iff
#print axioms Global366.fiber_finrank
#print axioms Global366.local_weight
#print axioms Global366.sum_local_degrees
#print axioms Global366.sum_by_place
#print axioms Global366.average_by_place
#print axioms Global366.sum_weights
#print axioms Global366.average_atPlace
