import Bridge366

/-! A fixed algebraic point has integral first jet in every fitted chart
    outside a finite set of rational primes. The exceptional primes
    depend only on the fixed point, even when the flags vary. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Polynomial Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

theorem eventually_unit_at {x : E} (hx : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val,
      VExact p.val (atPlace p v x) 0 := by
  have h : ∀ᶠ v : FinPlace E in cofinite, v.abv x = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one hx)
  rw [eventually_cofinite] at h ⊢
  refine (h.image FinPlace.resPrime).subset ?_
  intro q hq
  by_contra hq'
  apply hq
  intro v
  have h1 : v.val.abv x = 1 := by
    by_contra hv
    exact hq' ⟨v.val,hv,Subtype.ext v.property⟩
  simpa only [VExact,norm_atPlace,neg_zero,Real.rpow_zero] using h1

section Calculus
variable (F : Fontaine p) {x y a b : ℂ_[p]}

/-- A value and the proposed value of its first jet modulo integral error. -/
private def JetAt (x a : ℂ_[p]) : Prop :=
  VBound p.val x 0 ∧ VBound p.val (F.D x - a) 0

private theorem jetAdd (hx : JetAt F x a) (hy : JetAt F y b) :
    JetAt F (x+y) (a+b) := by
  refine ⟨hx.1.add hy.1,?_⟩
  apply ((add_err F hx.1 hy.1).add (hx.2.add hy.2)).congr
  ring

private theorem jetMul (hx : JetAt F x a) (hy : JetAt F y b) :
    JetAt F (x*y) (a*y+x*b) := by
  have hxy : VBound p.val (x*y) 0 := by simpa using hx.1.mul hy.1
  have err : VBound p.val (F.D (x*y)-x*F.D y-y*F.D x) 0 := by
    have h := F.D_mul x y
    rw [← norm_mul] at h
    exact h.trans hxy
  have extra := (hx.2.mul hy.1).add (hx.1.mul hy.2)
  rw [zero_add] at extra
  refine ⟨hxy,?_⟩
  apply (err.add extra).congr
  ring

private theorem jetConst (hx : Integral F x) : JetAt F x 0 :=
  ⟨hx.1,by simpa using hx.2⟩

private theorem jetSelf (hx : VBound p.val x 0) : JetAt F x (F.D x) :=
  ⟨hx,by rw [sub_self]; exact VBound.zero⟩

private theorem divideUnit (hu : VExact p.val x 0) (hx : Integral F x)
    (hxy : Integral F (x*y)) : Integral F y := by
  have hy : VBound p.val y 0 := hu.cancel_left (by simpa using hxy.1)
  have h := (jetMul F (jetConst F hx) (jetSelf F hy)).2
  rw [zero_mul,zero_add] at h
  refine ⟨hy,hu.cancel_left ?_⟩
  simpa using hxy.2.sub h

private theorem ratJet (q : ℚ) (hd : VExact p.val (q.den:ℂ_[p]) 0) :
    Integral F (q:ℂ_[p]) := by
  apply divideUnit F hd (by simpa using integralInt F q.den)
  rw [Rat.cast_def,mul_div_cancel₀ _ hd.ne]
  exact integralInt F q.num

end Calculus

/-- The chain rule holds modulo integral errors once the finitely many
    rational denominators and poles of the input have been removed. -/
private theorem polynomialJet (x : E) (hx : x ≠ 0) (q : ℚ[X]) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val,
      JetAt (prism p) (aeval (atPlace p v x) q)
        (aeval (atPlace p v x) (derivative q)*(prism p).D (atPlace p v x)) := by
  induction q using Polynomial.induction_on with
  | C q =>
    have hd : (q.den:E) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    filter_upwards [eventually_unit_at hd] with p hp
    intro v
    have hn : VExact p.val (q.den:ℂ_[p]) 0 := by simpa only [map_natCast] using hp v
    rw [aeval_C,derivative_C,map_zero,zero_mul]
    exact jetConst (prism p) (ratJet (prism p) q hn)
  | add q r hq hr =>
    filter_upwards [hq,hr] with p hq hr
    intro v
    rw [map_add,map_add,map_add,add_mul]
    exact jetAdd (prism p) (hq v) (hr v)
  | monomial n q hq =>
    filter_upwards [hq,eventually_unit_at hx] with p hq hp
    intro v
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one]
    have h := jetMul (prism p) (hq v) (jetSelf (prism p) (hp v).bound)
    simp only [map_mul,map_add,aeval_X] at h ⊢
    convert h using 1
    ring

theorem eventually_integral_jet {x : E} (hx : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val,
      Integral (prism p) (atPlace p v x) := by
  have hd : aeval x (derivative (minpoly ℚ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ x).aeval_derivative_ne_zero (minpoly.aeval ℚ x)
  filter_upwards [polynomialJet x hx (minpoly ℚ x),eventually_unit_at hx,
    eventually_unit_at hd] with p hm hu hd'
  intro v
  have h := (hm v).2
  rw [aeval_algHom_apply,minpoly.aeval,map_zero,Fontaine.D_zero,zero_sub,aeval_algHom_apply] at h
  exact ⟨(hu v).bound,(hd' v).cancel_left (by simpa using h.neg)⟩

/-- Every determinant-one chart of a primitive integral row is integral
    to first order when its new parameter is integral to order zero. -/
theorem integral_chart_jet {x y s A : ℂ_[p]} {f : Flag}
    (hx : Integral (prism p) x) (hy : Integral (prism p) y)
    (hu : VExact p.val y 0) (hc : Chart p x y f s A) :
    Integral (prism p) s := by
  have hA : VExact p.val A 0 := by
    have hx' : ‖x‖ ≤ 1 := small hx.1 le_rfl
    have hy' : ‖y‖ = 1 := by simpa [VExact] using hu
    simp only [VExact,neg_zero,Real.rpow_zero,← chart_content hc,hy',max_eq_right hx']
  have h1 : A = x * f.l - y * f.k := by
    rw [← hc.2.2.1,← hc.2.2.2]
    linear_combination -A * (f.det_cast (K:=ℂ_[p]))
  have h2 : A*s = y * f.i - x * f.j := by
    rw [← hc.2.2.1,← hc.2.2.2]
    linear_combination -A*s * (f.det_cast (K:=ℂ_[p]))
  apply divideUnit (prism p) hA
  · rw [h1]
    exact (hx.mul (integralInt _ _)).sub (hy.mul (integralInt _ _))
  · rw [h2]
    exact (hy.mul (integralInt _ _)).sub (hx.mul (integralInt _ _))

theorem goodOutside (x y : E) (h : Nonrational x y) :
    ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (v : PPlace E p.val) (t : Test p),
      Fits t (atPlace p v x) (atPlace p v y) → VBound p.val ((prism p).D t.s) 0 := by
  have hx : x ≠ 0 := by simpa using h.2 0
  have hgood := ((eventually_integral_jet hx).and (eventually_integral_jet h.1)).and
    (eventually_unit_at h.1)
  have hfin := eventually_cofinite.mp hgood
  refine ⟨hfin.toFinset,?_⟩
  intro p hp v t ht
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hp
  obtain ⟨A,hc⟩ := ht.1
  exact (integral_chart_jet (hp.1.1 v) (hp.1.2 v) (hp.2 v) hc).2

end
end Global366
#print axioms Global366.eventually_unit_at
#print axioms Global366.eventually_integral_jet
#print axioms Global366.integral_chart_jet
#print axioms Global366.goodOutside

