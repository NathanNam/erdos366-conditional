import PivotFontaine
import LiftShift93

/-! Integral representatives for the coefficient in the reciprocal row.
Clearing the denominator recovers both readings, including division
by ξ on the residue kernel. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)

def triangular (V B : F.A) : Quad F.A := ⟨V,B,0,V⟩

def numerator (V B U : F.A) (Y : F.A × F.A) : F.A :=
  ((triangular F V B).scale (U^2)).a * Y.1 + ((triangular F V B).scale (U^2)).b * Y.2

def GoodRow (s : ℂ_[p]) (V B : F.A) : Prop :=
  F.atShift j V ≠ 0 ∧ Lift93.shifted F j B = Lift93.shifted F j V * inl s

theorem clear_row {s : ℂ_[p]} {x : Lift93.B F} (hx : Lift93.loc F j x = inl s) :
    ∃ V B : F.A, GoodRow F j s V B ∧
      Lift93.incl F B = x * Lift93.incl F V ∧ ∃ k : ℕ, V = (p.val:F.A)^k := by
  obtain ⟨k,B,h⟩ := IsLocalization.Away.surj (p.val:F.A) x
  have he : Lift93.incl F B = x * Lift93.incl F ((p.val:F.A)^k) := by
    unfold Lift93.incl
    rw [map_pow]
    exact h.symm
  refine ⟨_,B,⟨?_,?_⟩,he,k,rfl⟩
  · rw [map_pow,map_natCast]
    exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
  · rw [← Lift93.loc_incl,he,map_mul,hx,Lift93.loc_incl,mul_comm]

theorem good_exists (s : ℂ_[p]) : ∃ V B, GoodRow F j s V B := by
  obtain ⟨x,hx⟩ := Lift93.loc_surj F j (inl s)
  obtain ⟨V,B,h,_⟩ := clear_row F j hx
  exact ⟨V,B,h⟩

variable {V B U : F.A} {s : ℂ_[p]}

theorem numerator_value (h : GoodRow F j s V B) (Y : F.A × F.A) :
    Lift93.shifted F j (numerator F V B U Y) =
      Lift93.shifted F j V * Read366.value F j (U^2) s Y := by
  change Lift93.shifted F j (V*U^2*Y.1+B*Y.2) =
    Lift93.shifted F j V * (Lift93.shifted F j (U^2*Y.1) + inl s * Lift93.shifted F j Y.2)
  rw [mul_assoc,map_add,map_mul,map_mul _ B,h.2]
  ring

theorem numerator_kernel (h : GoodRow F j s V B) (Y : F.A × F.A) :
    F.ξ j ^ 2 ∣ numerator F V B U Y ↔
      Read366.first F j (U^2) s Y = 0 ∧ Read366.second F j (U^2) s Y = 0 := by
  have hv : IsUnit (Lift93.shifted F j V) := by
    rw [isUnit_iff_isUnit_fst,Lift93.first,isUnit_iff_ne_zero]
    exact h.1
  rw [← Lift93.shifted_zero,numerator_value F j h,hv.mul_right_eq_zero,
    Read366.first, Read366.second, neg_eq_zero]
  exact ⟨fun e => ⟨by rw [e]; rfl,by rw [e]; rfl⟩,fun e => TrivSqZeroExt.ext e.1 e.2⟩

open LiftRead93 Lift93 in
theorem numerator_reciprocal (h : GoodRow F j s V B) (hu : F.atShift j U ≠ 0)
    (Y : F.A × F.A) :
    liftA F j (numerator F V B U Y) = liftA F j (V*U) *
      reciprocal F j U (const F j s) Y := by
  apply (iso F j).injective
  rw [map_mul (iso F j),iso_liftA,iso_liftA]
  have he := represents F j hu (iso_const F j s) Y
  unfold Read366.Represents at he
  change Lift93.shifted F j _ = Lift93.shifted F j (V*U) * _
  rw [numerator_value F j h,map_mul,mul_assoc,← he]
  rfl

open LiftRead93 Lift93 in
theorem first_output (h : GoodRow F j s V B) (hu : F.atShift j U ≠ 0)
    (Y : F.A × F.A) :
    F.atShift j (numerator F V B U Y) / F.atShift j (V*U) =
      res F j (reciprocal F j U (const F j s) Y) := by
  have he := congrArg (res F j) (numerator_reciprocal F j h hu Y)
  rw [res_liftA,map_mul,res_liftA] at he
  rw [he,mul_comm,mul_div_cancel_right₀ _ (by rw [map_mul]; exact mul_ne_zero h.1 hu)]

open LiftRead93 Lift93 in
theorem second_output (h : GoodRow F j s V B) (hu : F.atShift j U ≠ 0)
    (Y : F.A × F.A) {Z : F.A} (hz : numerator F V B U Y = F.ξ j * Z) :
    F.atShift j Z / F.atShift j (V*U) =
      coeff F j (reciprocal F j U (const F j s) Y) := by
  have he := numerator_reciprocal F j h hu Y
  rw [hz,map_mul] at he
  have hw : F.atShift j (V*U) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h.1 hu
  have hm : reciprocal F j U (const F j s) Y =
      xi F j * (Ring.inverse (liftA F j (V*U)) * liftA F j Z) := by
    apply (unit_shift F j hw).mul_left_cancel
    rw [← he,xi,mul_left_comm (liftA F j (V*U)),← mul_assoc (liftA F j (V*U)),
      Ring.mul_inverse_cancel _ (unit_shift F j hw),one_mul]
  rw [coeff_eq F j hm,map_mul (res F j),res_liftA]
  have hi := congrArg (res F j) (Ring.mul_inverse_cancel _ (unit_shift F j hw))
  rw [map_mul,res_liftA,map_one] at hi
  rw [div_eq_iff hw,mul_right_comm,mul_comm _ (F.atShift j (V*U)),hi,one_mul]

def RationalShift (q : ℚ) (U : F.A) : Prop :=
  U ∈ F.T ∧ ∀ i : ℕ, VExact p.val (F.atShift i U) ((p.val:ℝ)^i*(q/2:ℝ))

theorem shift_exists (q : ℚ) (hq : 0 ≤ q) : ∃ U, RationalShift F q U := by
  obtain ⟨U,h,hu⟩ := LiftShift93.simultaneous F 0 q hq
  exact ⟨U,h,by simpa only [pow_zero,div_one] using hu⟩

def triRows (V B : Fin 8 → F.A) (i : Fin 8) := triangular F (V i) (B i)

def CostIdentity (n : ℕ) (u : ℝ) (V B : Fin 8 → F.A) (U : F.A) : Prop :=
  powerCost (points F 8) (fontaineData p 8) (denominators F V U) n
      (shifted F (triRows F V B) U) (L192 p u) (M192 p u n) =
    Orders.J n * (twoCost (points F 8) (fontaineData p 8) (denominators F V U)
      (shifted F (triRows F V B) U) (L192 p u) -
        (fontaineData p 8).C (fun i => (levels p u i:ℝ))/2) +
        (n+1:ℝ)*(fontaineData p 8).C (fun i => (n:ℝ)*traceLevels p u i)

theorem finite_reciprocal {q : ℚ} (hu : RationalShift F q U)
    {s : Fin 8 → ℂ_[p]} {V B : Fin 8 → F.A}
    (h : ∀ i, GoodRow F i.val (s i) (V i) (B i))
    (n : ℕ) (he : Even n) (u : ℝ) (hu' : 1 ≤ u) : CostIdentity F n u V B U := by
  apply finite_W10 F n he u hu' (triRows F V B) V U
    (fun i => (h i).1) (fun i => (hu.2 i.val).ne)
  intro i
  simp [triRows,triangular,Quad.det,sq]

theorem realized (q : ℚ) (hq : 0 ≤ q) (s : Fin 8 → ℂ_[p]) :
    ∃ U V B, RationalShift F q U ∧ (∀ i : Fin 8, GoodRow F i.val (s i) (V i) (B i)) ∧
      ∀ n : ℕ, Even n → ∀ u : ℝ, 1 ≤ u → CostIdentity F n u V B U := by
  obtain ⟨U,hu⟩ := shift_exists F q hq
  choose V B h using fun i : Fin 8 => good_exists F i.val (s i)
  exact ⟨U,V,B,hu,h,finite_reciprocal F hu h⟩

end
end Global366.SymStep
#print axioms Global366.SymStep.numerator_kernel
#print axioms Global366.SymStep.numerator_reciprocal
#print axioms Global366.SymStep.first_output
#print axioms Global366.SymStep.second_output
#print axioms Global366.SymStep.realized
