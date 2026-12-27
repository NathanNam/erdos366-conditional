import Lift93
import Isolated

/-! The reciprocal row on A[1/p]/(ξⱼ²). The first reading is its residue.
On the residue kernel the second reading is the residue of any quotient
by ξⱼ. Its value is independent of that quotient. -/
namespace LiftRead93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Lift93 TrivSqZeroExt Spectral93 Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)
variable {U : F.A} {s : ℂ_[p]} {u : Layer F j} {c d w r : ℝ}

def xi := liftA F j (F.ξ j)

theorem iso_xi : iso F j (xi F j) = ⟨0,-1⟩ := loc_xi F j

theorem eval_xi : res F j (xi F j) = 0 :=
  (res_liftA F j _).trans (F.atShift_ξ j)

theorem first (x : Layer F j) : fst (iso F j x) = res F j x := rfl

/-- This expression is a reading by division only on the residue kernel. -/
def coeff (x : Layer F j) := -snd (iso F j x)

theorem coeff_mul (z : Layer F j) : coeff F j (xi F j * z) = res F j z := by
  rw [coeff,map_mul,DualNumber.snd_mul,first,first,eval_xi,iso_xi]
  change -(0 * _ + -1 * _) = _
  ring

theorem coeff_eq {x z : Layer F j} (hz : x = xi F j * z) :
    coeff F j x = res F j z := hz.symm ▸ coeff_mul F j z

theorem independent {x z z' : Layer F j} (hz : x = xi F j * z)
    (hz' : x = xi F j * z') : res F j z = res F j z' :=
  (coeff_eq F j hz).symm.trans (coeff_eq F j hz')

theorem kernel (x : Layer F j) : res F j x = 0 ↔ xi F j ∣ x := by
  constructor
  · intro h
    refine ⟨const F j (coeff F j x),?_⟩
    apply (iso F j).injective
    apply TrivSqZeroExt.ext
    · rw [first,first,h,map_mul,eval_xi,zero_mul]
    · apply neg_injective
      change coeff F j x = coeff F j (xi F j * const F j (coeff F j x))
      rw [coeff_mul,res_const]
  · rintro ⟨z,rfl⟩
    rw [map_mul,eval_xi,zero_mul]

/-- A vanishing first coordinate is exactly the condition for a second
reading by division. The residue of the quotient is unique. -/
theorem readings {x : Layer F j} (hx : res F j x = 0) :
    ∃! y : ℂ_[p], ∃ z : Layer F j, x = xi F j * z ∧ res F j z = y := by
  obtain ⟨z,hz⟩ := (kernel F j _).mp hx
  refine ⟨coeff F j x, ⟨z,hz,(coeff_eq F j hz).symm⟩,?_⟩
  rintro y ⟨t,ht,rfl⟩
  exact (coeff_eq F j ht).symm

theorem unit_shift (hu : F.atShift j U ≠ 0) : IsUnit (liftA F j U) := by
  rw [← isUnit_map_iff (iso F j), isUnit_iff_isUnit_fst,first,res_liftA,isUnit_iff_ne_zero]
  exact hu

/-- Opposite shifts, with an arbitrary coefficient in the second column. -/
def reciprocal (U : F.A) (u : Layer F j) (Y : F.A × F.A) : Layer F j :=
  liftA F j U * liftA F j Y.1 +
    Ring.inverse (liftA F j U) * (u * liftA F j Y.2)

theorem cleared (hu : F.atShift j U ≠ 0) (u : Layer F j) (Y : F.A × F.A) :
    liftA F j U * reciprocal F j U u Y =
      liftA F j (U^2 * Y.1) + u * liftA F j Y.2 := by
  rw [reciprocal,mul_add,← mul_assoc,← mul_assoc,
    Ring.mul_inverse_cancel _ (unit_shift F j hu),one_mul,map_mul,map_pow,sq (liftA F j U)]

theorem eval_row (hu : F.atShift j U ≠ 0) (u : Layer F j) (Y : F.A × F.A) :
    res F j (reciprocal F j U u Y) = F.atShift j U * F.atShift j Y.1 +
      (F.atShift j U)⁻¹ * (res F j u * F.atShift j Y.2) := by
  apply mul_left_cancel₀ hu
  have e := congrArg (res F j) (cleared F j hu u Y)
  rw [map_mul,res_liftA,map_add,res_liftA,map_mul (res F j),res_liftA,map_mul,map_pow] at e
  rw [e,mul_add,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hu,one_mul,sq]

theorem represents (hu : F.atShift j U ≠ 0) (he : iso F j u = inl s)
    (Y : F.A × F.A) :
    Read366.Represents F j U s Y (iso F j (reciprocal F j U u Y)) := by
  have h := congrArg (iso F j) (cleared F j hu u Y)
  rw [map_mul,iso_liftA,map_add,map_mul (iso F j),iso_liftA,iso_liftA,he] at h
  exact h

theorem one (hu : VExact p.val (F.atShift j U) (w/r/2))
    (hs : VBound p.val s c) (X : F.A × F.A) :
    VBound p.val (res F j (reciprocal F j U (const F j s) X)) (layerOne c w r) :=
  Read366.one F j hu hs (represents F j hu.ne (iso_const F j s) X)

theorem two (ht : U ∈ F.T) (hu : VExact p.val (F.atShift j U) (w/r/2))
    (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    (X Y : F.A × F.A) {z : Layer F j}
    (hz : reciprocal F j U (const F j s) Y = xi F j * z) :
    VBound p.val (res F j (reciprocal F j U (const F j s) X) * res F j z)
      (layerTwo c d w r) := by
  rw [← coeff_eq F j hz]
  exact Read366.two F j ht hu hc hs hd (represents F j hu.ne (iso_const F j s) X)
    (represents F j hu.ne (iso_const F j s) Y) ((kernel F j _).mpr ⟨z,hz⟩)

theorem one_lift {q : ℚ[X]} (hq : q.Separable)
    (ha : aeval u q = 0) (he : res F j u = s)
    (hu : VExact p.val (F.atShift j U) (w/r/2))
    (hs : VBound p.val s c) (X : F.A × F.A) :
    VBound p.val (res F j (reciprocal F j U u X)) (layerOne c w r) := by
  have e : u = const F j s := (iso F j).injective
    ((iso_root F j hq ha he).trans (iso_const F j s).symm)
  rw [e]
  exact one F j hu hs X

theorem two_lift {q : ℚ[X]} (hq : q.Separable)
    (ha : aeval u q = 0) (he : res F j u = s)
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift j U) (w/r/2))
    (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    (X Y : F.A × F.A) {z : Layer F j}
    (hz : reciprocal F j U u Y = xi F j * z) :
    VBound p.val (res F j (reciprocal F j U u X) * res F j z)
      (layerTwo c d w r) := by
  have e : u = const F j s := (iso F j).injective
    ((iso_root F j hq ha he).trans (iso_const F j s).symm)
  rw [e] at hz ⊢
  exact two F j ht hu hc hs hd X Y hz

end
end LiftRead93
#print axioms LiftRead93.coeff_eq
#print axioms LiftRead93.independent
#print axioms LiftRead93.kernel
#print axioms LiftRead93.readings
#print axioms LiftRead93.eval_row
#print axioms LiftRead93.represents
#print axioms LiftRead93.one
#print axioms LiftRead93.two
#print axioms LiftRead93.one_lift
#print axioms LiftRead93.two_lift
