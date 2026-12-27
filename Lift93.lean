import OAI.NumberTheory.Beal.Jets.FontaineDual
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Separable

/-! First-order constants at a shifted Fontaine parameter.
A separable lift below satisfies its polynomial through order two.
Vanishing only at the residue suffices neither for this hypothesis
nor for a zero second coefficient. -/
namespace Lift93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

section Separable
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- A separable polynomial has a unique lift of each root to the dual numbers. -/
theorem unique_root {q : R[X]} (hq : q.Separable) {t : DualNumber K} {s : K}
    (ht : aeval t q = 0) (hs : fst t = s) : t = inl s := by
  have h0 : aeval s q = 0 := by
    rw [← hs]
    change aeval (fstHom R K K t) q = 0
    rw [aeval_algHom_apply,ht,map_zero]
  have e (f : R[X]) : aeval (inl s : DualNumber K) f = inl (aeval s f) :=
    aeval_algHom_apply (inlAlgHom R K K) _ _
  have hn : aeval s q.derivative ≠ 0 := hq.aeval_derivative_ne_zero h0
  have hsq : (t - inl s)^2 = 0 := by
    apply TrivSqZeroExt.ext <;> simp [sq,hs]
  have h := q.aeval_add_of_sq_eq_zero (inl s) _ hsq
  rw [add_sub_cancel,ht,e,e,h0,inl_zero,zero_add] at h
  have hu : IsUnit (inl (aeval s q.derivative) : DualNumber K) :=
    isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp h.symm)

theorem snd_root {q : R[X]} (hq : q.Separable) {t : DualNumber K}
    (ht : aeval t q = 0) : snd t = 0 := by
  simpa using congrArg snd (unique_root hq ht rfl)

end Separable

/-- Any image of an algebraic constant from a characteristic-zero domain
has zero infinitesimal component, independently of a choice of embedding. -/
theorem image_algebraic {E K : Type*} [CommRing E] [IsDomain E] [Algebra ℚ E]
    [Field K] [CharZero K] (φ : E →+* DualNumber K) {x : E} (hx : IsAlgebraic ℚ x) :
    φ x = inl (fst (φ x)) := by
  apply unique_root (minpoly.irreducible hx.isIntegral).separable _ rfl
  rw [← RingHom.toRatAlgHom_apply φ, aeval_algHom_apply, minpoly.aeval, map_zero]

variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)

def shifted := F.dual.comp (F.frob j).toRingHom

@[simp] theorem shifted_apply (x : F.A) :
    shifted F j x = F.dual (F.frob j x) := rfl

@[simp] theorem first (x : F.A) : fst (shifted F j x) = F.atShift j x :=
  F.fst_dual _

@[simp] theorem second_xi : snd (shifted F j (F.ξ j)) = -1 := by
  simp

theorem shifted_zero (x : F.A) :
    shifted F j x = 0 ↔ F.ξ j ^ 2 ∣ x := by
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := F.dvd_of_atShift (show F.atShift j x = 0 by rw [← first,hx];rfl)
    have h := congrArg snd hx
    simp only [map_mul,DualNumber.snd_mul,first,second_xi,F.atShift_ξ,
      zero_mul,zero_add,neg_one_mul,snd_zero,neg_eq_zero] at h
    rw [sq]
    exact mul_dvd_mul_left _ (F.dvd_of_atShift h)
  · rintro ⟨y,rfl⟩
    have h : shifted F j (F.ξ j)^2 = 0 := by
      apply TrivSqZeroExt.ext <;>
        simp only [sq,fst_mul,DualNumber.snd_mul,first,F.atShift_ξ, zero_mul,mul_zero,
        zero_add,fst_zero,snd_zero]
    rw [map_mul,map_pow,h,zero_mul]

theorem shifted_kernel :
    RingHom.ker (shifted F j) = Ideal.span {F.ξ j ^ 2} := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,shifted_zero]

/-! Invert p before taking the quotient. Every residue is then attained. -/
open OAI.NumberTheory.Transcendence.Arith.Local

abbrev B := Localization.Away (p.val : F.A)
abbrev incl := algebraMap F.A (B F)
def pinv : B F := IsLocalization.Away.invSelf (p.val : F.A)

theorem shifted_p : IsUnit (shifted F j (p.val : F.A)) := by
  rw [isUnit_iff_isUnit_fst,first,map_natCast,isUnit_iff_ne_zero]
  exact_mod_cast p.prop.ne_zero

def loc : B F →+* DualNumber ℂ_[p] :=
  IsLocalization.Away.lift (p.val : F.A) (shifted_p F j)

theorem loc_incl (x : F.A) : loc F j (incl F x) = shifted F j x :=
  IsLocalization.Away.lift_eq _ _ _

theorem loc_pinv : loc F j (pinv F) = inl (p.val : ℂ_[p])⁻¹ := by
  apply (shifted_p F j).mul_left_cancel
  rw [← loc_incl,← map_mul, pinv, incl, IsLocalization.Away.mul_invSelf,map_one,
    loc_incl,map_natCast]
  apply TrivSqZeroExt.ext
  · simp [mul_inv_cancel₀ (show (p.val : ℂ_[p]) ≠ 0 by exact_mod_cast p.prop.ne_zero)]
  · simp

theorem loc_xi : loc F j (incl F (F.ξ j)) = ⟨0,-1⟩ := by
  rw [loc_incl]
  exact TrivSqZeroExt.ext ((first F j _).trans (F.atShift_ξ _)) (second_xi F j)

theorem loc_first_surj (s : ℂ_[p]) : ∃ x, fst (loc F j x) = s := by
  by_cases hs : s = 0
  · exact ⟨0,by simp [hs]⟩
  have hp : (p.val : ℂ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hs))
    (norm_p_lt_one p ℂ_[p])
  have h : ‖s * (p.val : ℂ_[p]) ^ n‖ ≤ 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)).trans
      (le_of_eq (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs)))
  refine ⟨incl F (F.br j (s * (p.val : ℂ_[p]) ^ n)) * pinv F ^ n,?_⟩
  rw [map_mul,map_pow,loc_incl,loc_pinv,fst_mul,first,F.br_spec j h,
    fst_pow,fst_inl,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hp),mul_one]

theorem loc_surj : Function.Surjective (loc F j) := by
  intro t
  obtain ⟨x,hx⟩ := loc_first_surj F j (fst t)
  obtain ⟨y,hy⟩ := loc_first_surj F j (snd (loc F j x) - snd t)
  refine ⟨x + incl F (F.ξ j) * y,?_⟩
  rw [map_add,map_mul,loc_incl]
  apply TrivSqZeroExt.ext
  · rw [fst_add,fst_mul,hx,first,F.atShift_ξ,zero_mul,add_zero]
  · rw [snd_add,DualNumber.snd_mul,hy,first,second_xi,F.atShift_ξ]
    ring

theorem loc_zero (x : B F) : loc F j x = 0 ↔ incl F (F.ξ j) ^ 2 ∣ x := by
  constructor
  · intro hx
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (p.val : F.A) x
    have ht : shifted F j a = 0 := by
      rw [← loc_incl,incl,← ha,map_mul,hx,zero_mul]
    have hd := map_dvd (incl F) ((shifted_zero F j a).mp ht)
    rw [map_pow,incl,← ha] at hd
    exact ((IsLocalization.Away.algebraMap_isUnit (S := B F) (p.val : F.A)).pow n).dvd_mul_right.mp hd
  · rintro ⟨y,rfl⟩
    rw [map_mul,← map_pow,loc_incl,(shifted_zero F j _).mpr dvd_rfl,zero_mul]

theorem loc_kernel :
    RingHom.ker (loc F j) = Ideal.span {incl F (F.ξ j) ^ 2} := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,loc_zero]

abbrev Layer := (B F) ⧸ Ideal.span {incl F (F.ξ j) ^ 2}

def iso : Layer F j ≃+* DualNumber ℂ_[p] :=
  (Ideal.quotEquivOfEq (loc_kernel F j).symm).trans
    (RingHom.quotientKerEquivOfSurjective (loc_surj F j))

def reduce : B F →+* Layer F j := Ideal.Quotient.mk _

theorem iso_reduce (x : B F) : iso F j (reduce F j x) = loc F j x := rfl

def liftA : F.A →+* Layer F j := (reduce F j).comp (incl F)

theorem iso_liftA (x : F.A) : iso F j (liftA F j x) = F.dual (F.frob j x) :=
  loc_incl F j x

theorem iso_pinv : iso F j (reduce F j (pinv F)) = inl (p.val : ℂ_[p])⁻¹ :=
  loc_pinv F j

def const : ℂ_[p] →+* Layer F j :=
  (iso F j).symm.toRingHom.comp (inlHom _ _)

theorem iso_const (s : ℂ_[p]) : iso F j (const F j s) = inl s :=
  (iso F j).apply_symm_apply _

def res : Layer F j →+* ℂ_[p] :=
  (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp (iso F j).toRingHom

theorem res_liftA (x : F.A) : res F j (liftA F j x) = F.atShift j x := by
  change fst (iso F j (liftA F j x)) = _
  rw [iso_liftA,F.fst_dual,Fontaine.atShift_apply]

theorem res_const (s : ℂ_[p]) : res F j (const F j s) = s := by
  change fst (iso F j (const F j s)) = _
  rw [iso_const,fst_inl]

/-- The rational algebra structure is induced by the constant map. -/
scoped instance ratAlg : Algebra ℚ (Layer F j) :=
  ((const F j).comp (algebraMap ℚ ℂ_[p])).toAlgebra


/-- A specified separable lift maps to the constant dual number. -/
theorem iso_root {q : ℚ[X]} (hq : q.Separable) {u : Layer F j} {s : ℂ_[p]}
    (hu : aeval u q = 0) (hs : res F j u = s) : iso F j u = inl s := by
  refine unique_root hq ?_ hs
  change aeval ((iso F j).toRingHom.toRatAlgHom u) q = _
  rw [aeval_algHom_apply,hu,map_zero]

theorem unique_lift {q : ℚ[X]} (hq : q.Separable) {s : ℂ_[p]}
    (hs : aeval s q = 0) : ∃! u : Layer F j, res F j u = s ∧ aeval u q = 0 := by
  refine ⟨const F j s,⟨res_const F j s,?_⟩,?_⟩
  · rw [← RingHom.toRatAlgHom_apply (const F j),aeval_algHom_apply,hs,map_zero]
  · rintro u ⟨h,h'⟩
    apply (iso F j).injective
    rw [iso_root F j hq h' h,iso_const]

/-- For an algebraic residue, using its minimal polynomial gives a unique lift. -/
theorem algebraic_lift {s : ℂ_[p]} (hs : IsAlgebraic ℚ s) :
    ∃! u : Layer F j, res F j u = s ∧ aeval u (minpoly ℚ s) = 0 :=
  unique_lift F j (minpoly.irreducible hs.isIntegral).separable (minpoly.aeval _ _)

/-- In the row used for the two readings, the second column is multiplied
by an algebraic lift. Its dual coefficient has zero infinitesimal part. -/
theorem row {q : ℚ[X]} (hq : q.Separable) {u : Layer F j} {s : ℂ_[p]}
    (hu : aeval u q = 0) (hs : res F j u = s) (R : F.A) (Y : F.A × F.A) :
    iso F j (liftA F j (R * Y.1) + u * liftA F j Y.2) =
      F.dual (F.frob j (R * Y.1)) + inl s * F.dual (F.frob j Y.2) := by
  rw [map_add,map_mul (iso F j),iso_liftA,iso_liftA,iso_root F j hq hu hs]

theorem row_scaled {q : ℚ[X]} (hq : q.Separable) {u : Layer F j} {s : ℂ_[p]}
    (hu : aeval u q = 0) (hs : res F j u = s) (n : ℕ) (R : F.A) (Y : F.A × F.A) :
    iso F j (reduce F j (pinv F) ^ n * (liftA F j (R * Y.1) + u * liftA F j Y.2)) =
      inl ((p.val : ℂ_[p])⁻¹ ^ n) *
        (F.dual (F.frob j (R * Y.1)) + inl s * F.dual (F.frob j Y.2)) := by
  rw [map_mul,map_pow,iso_pinv,row F j hq hu hs, inl_pow]

end
end Lift93
#print axioms Lift93.unique_root
#print axioms Lift93.snd_root
#print axioms Lift93.image_algebraic
#print axioms Lift93.shifted_kernel
#print axioms Lift93.loc_kernel
#print axioms Lift93.iso
#print axioms Lift93.iso_reduce
#print axioms Lift93.iso_root
#print axioms Lift93.unique_lift
#print axioms Lift93.algebraic_lift
#print axioms Lift93.row
#print axioms Lift93.row_scaled
