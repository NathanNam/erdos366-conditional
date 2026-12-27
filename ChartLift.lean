import Point
import LiftRead93

/-! A fitted slope at a number-field place is algebraic. Each dual-number
row is the image of the reciprocal row in A[1/p]/(ξⱼ²), using the unique
lift of that slope as a root of its rational minimal polynomial. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Lift93 TrivSqZeroExt Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable {v : PPlace E p.val} {x y : E} {t : Test p}

theorem Fits.ratio (h : Fits t (atPlace p v x) (atPlace p v y)) :
    (t.f.l:E)*x - t.f.k*y ≠ 0 ∧
    t.s = atPlace p v (((t.f.i:E)*y - t.f.j*x) / ((t.f.l:E)*x - t.f.k*y)) := by
  obtain ⟨A,hA,_,hx,hy⟩ := h.1
  have hd := t.f.det_cast (K:=ℂ_[p])
  have den : atPlace p v ((t.f.l:E)*x - t.f.k*y) = A := by
    rw [map_sub,map_mul,map_mul,map_intCast,map_intCast,← hx,← hy]
    linear_combination A * hd
  constructor
  · intro he
    rw [he,map_zero] at den
    exact hA den.symm
  · rw [map_div₀,den,eq_div_iff hA,map_sub,map_mul,map_mul,map_intCast,map_intCast,← hx,← hy]
    linear_combination -A * t.s * hd

theorem Fits.algebraic (h : Fits t (atPlace p v x) (atPlace p v y)) :
    IsAlgebraic ℚ t.s := by
  rw [h.ratio.2]
  exact IsAlgebraic.algHom _ (Algebra.IsAlgebraic.isAlgebraic _)

theorem Fits.algebraic_padic (h : Fits t (atPlace p v x) (atPlace p v y)) :
    IsAlgebraic ℚ_[p.val] t.s :=
  h.algebraic.tower_top _

variable (F : Fontaine p) (j : ℕ)

/-- The nonvanishing shift is a unit in the layer, so clearing it loses
neither an output nor a kernel condition. -/
theorem represents_layer {s : ℂ_[p]} (hs : IsAlgebraic ℚ s)
    {u : Layer F j} (hr : res F j u = s) (ha : aeval u (minpoly ℚ s) = 0)
    {U : F.A} (hu : F.atShift j U ≠ 0) (Y : Col F) (z : DualNumber ℂ_[p]) :
    Represents F j U s Y z ↔ z = iso F j (LiftRead93.reciprocal F j U u Y) := by
  have he := iso_root F j (minpoly.irreducible hs.isIntegral).separable ha hr
  have h := LiftRead93.represents F j hu he Y
  have hi : IsUnit (F.dual (F.frob j U)) := by
    rw [← iso_liftA F j]
    exact (LiftRead93.unit_shift F j hu).map (iso F j)
  constructor
  · intro hz
    exact hi.mul_left_cancel (hz.trans h.symm)
  · rintro rfl
    exact h

theorem Fits.unique_layer (h : Fits t (atPlace p v x) (atPlace p v y)) :
    ∃! u : Layer F j, res F j u = t.s ∧ aeval u (minpoly ℚ t.s) = 0 ∧
      ∀ U : F.A, F.atShift j U ≠ 0 → ∀ (Y : Col F) (z : DualNumber ℂ_[p]),
      (Represents F j U t.s Y z ↔ z = iso F j (LiftRead93.reciprocal F j U u Y)) := by
  obtain ⟨u,⟨hr,ha⟩,uniq⟩ := algebraic_lift F j h.algebraic
  exact ⟨u,⟨hr,ha,fun _ hu => represents_layer F j h.algebraic hr ha hu⟩,
    fun z hz => uniq z ⟨hz.1,hz.2.1⟩⟩

/-- On the first kernel the recorded second component is the residue
of any quotient by ξⱼ in the actual layer. -/
theorem layer_readings {U : F.A} {u : Layer F j} {Y : Col F} {z : DualNumber ℂ_[p]}
    (hz : z = iso F j (LiftRead93.reciprocal F j U u Y)) :
    fst z = res F j (LiftRead93.reciprocal F j U u Y) ∧
    (fst z = 0 ↔ ∃ q : Layer F j,
      LiftRead93.reciprocal F j U u Y = LiftRead93.xi F j * q ∧ res F j q = -snd z) := by
  subst z
  refine ⟨rfl,?_⟩
  rw [LiftRead93.first,LiftRead93.kernel]
  exact ⟨fun ⟨q,hq⟩ => ⟨q,hq,(LiftRead93.coeff_eq F j hq).symm⟩,
    fun ⟨q,hq,_⟩ => ⟨q,hq⟩⟩

end
end Global366
#print axioms Global366.Fits.ratio
#print axioms Global366.Fits.algebraic_padic
#print axioms Global366.Fits.unique_layer
#print axioms Global366.layer_readings
