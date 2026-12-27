import FontaineFamily93

/-! Positivity of the primitive flag heights, chart coordinates,
p-adic content, and the determinant-one change of variables in the
shifted lattice. The metric formula uses the same quadratic form as
the archimedean terms for the marks. -/
namespace Fontaine93.Flag
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable (f : Flag)

theorem form_pos : 1 ≤ f.form := by
  unfold form
  by_contra! h
  have h1 : f.i=0 := by
    have : f.i^2 ≤ 0 := by nlinarith [sq_nonneg f.j,sq_nonneg (f.i+f.j)]
    nlinarith [sq_nonneg f.i]
  have h2 : f.j=0 := by
    rw [h1] at h
    nlinarith [sq_nonneg f.j]
  have hd := f.det
  rw [h1,h2] at hd
  norm_num at hd

/-- Squared hexagonal norm of the integral row. -/
def normSq : ℝ :=
  ((f.i:ℝ)^2 + (f.j:ℝ)^2 + ((f.i:ℝ)+f.j)^2) / Real.sqrt 3

def metricScale := Real.sqrt (2/Real.sqrt 3)

theorem metricScale_pos : 0 < metricScale := by unfold metricScale; positivity

theorem metric_det : metricScale * metricScale⁻¹ - (metricScale/2)*0 = 1 := by
  rw [mul_inv_cancel₀ metricScale_pos.ne',mul_zero,sub_zero]

/-- The coordinate map is multiplication by a determinant-one lower
triangular matrix with rows (s,0), (s/2,1/s). -/
theorem metric_formula (x y : ℝ) :
    (x*metricScale + y*(metricScale/2))^2 + (y*metricScale⁻¹)^2 =
      (x^2 + y^2 + (x+y)^2) / Real.sqrt 3 := by
  have h : metricScale^2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
  rw [show x*metricScale+y*(metricScale/2)=(x+y/2)*metricScale by ring,
    mul_pow,mul_pow,inv_pow,h]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  field_simp
  linear_combination y^2*hs

theorem metric_complex (x y : ℂ) :
    ‖x*(metricScale:ℂ) + y*((metricScale/2:ℝ):ℂ)‖^2 +
        ‖y*((metricScale⁻¹:ℝ):ℂ)‖^2 =
      (‖x‖^2 + ‖y‖^2 + ‖x+y‖^2) / Real.sqrt 3 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,sub_zero]
  linear_combination metric_formula x.re y.re + metric_formula x.im y.im

theorem normSq_formula : f.normSq = 2*(f.form:ℝ)/Real.sqrt 3 := by
  unfold normSq form
  push_cast
  ring

theorem normSq_gt_one : 1 < f.normSq := by
  have h : (1:ℝ) ≤ f.form := by exact_mod_cast f.form_pos
  rw [normSq_formula,lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem fourth : f.normSq^2 = (4/3)*(f.form:ℝ)^2 := by
  rw [normSq_formula,div_pow,Real.sq_sqrt (by norm_num)]
  ring

theorem height : Real.log (Real.sqrt f.normSq) = Real.log ((4/3)*(f.form:ℝ)^2)/4 := by
  have h := f.normSq_gt_one
  rw [← fourth,Real.log_pow,Real.log_sqrt (by linarith)]
  push_cast
  ring

theorem height_pos : 0 < Real.log ((4/3)*(f.form:ℝ)^2)/4 := by
  rw [← fourth]
  exact div_pos (Real.log_pos (by nlinarith [f.normSq_gt_one])) (by norm_num)

section Matrix
variable {K : Type*} [CommRing K]

theorem det_cast : (f.i:K)*f.l - f.j*f.k=1 := by
  have e := congrArg (fun z : ℤ => (z:K)) f.det
  simpa using e

/-- Inverse to the map taking a column to its two flag coordinates. -/
theorem inverse (x y : K) :
    (f.i:K)*(f.l*x-f.j*y)+f.j*(f.i*y-f.k*x)=x ∧
    (f.k:K)*(f.l*x-f.j*y)+f.l*(f.i*y-f.k*x)=y := by
  constructor
  · linear_combination x * (f.det_cast (K:=K))
  · linear_combination y * (f.det_cast (K:=K))

theorem normal_det (s : K) :
    ((f.i:K)+s*f.k)*f.l - ((f.j:K)+s*f.l)*f.k=1 := by
  linear_combination f.det_cast (K:=K)

end Matrix

section Lattice
variable {K : Type*} [Field K]

/-- The flag lattice is parametrized by two independent coordinates.
When the two flag values are T·x and T⁻¹·y, clearing the denominator
gives exactly the shifted value T²·x + s·y. -/
theorem shifted {T : K} (hT : T ≠ 0) (s x y : K) :
    ∃ v w : K, f.i*v+f.j*w=T*x ∧ f.k*v+f.l*w=T⁻¹*y ∧
      T*((f.i+s*f.k)*v+(f.j+s*f.l)*w)=T^2*x+s*y := by
  have h := f.inverse (T*x) (T⁻¹*y)
  refine ⟨_,_,h.1,h.2,?_⟩
  generalize f.l*(T*x)-(f.j:K)*(T⁻¹*y) = v at h ⊢
  generalize f.i*(T⁻¹*y)-(f.k:K)*(T*x) = w at h ⊢
  have h' : T*(T⁻¹*y)=y := by rw [← mul_assoc,mul_inv_cancel₀ hT,one_mul]
  linear_combination T*h.1 + T*s*h.2 + s*h'
end Lattice

section Padic
variable {p : Nat.Primes} {ζ U s : ℂ_[p]} {e : ℝ}

theorem coordinates (ζ U : ℂ_[p]) :
    f.first ζ U*f.i+f.second ζ U*f.k=1-U ∧
    f.first ζ U*f.j+f.second ζ U*f.l=ζ-ζ^2*U := by
  unfold first second
  constructor
  · linear_combination (1-U) * (f.det_cast (K:=ℂ_[p]))
  · linear_combination (ζ-ζ^2*U) * (f.det_cast (K:=ℂ_[p]))

theorem representative (he : VExact p.val (f.first ζ U) e) :
    f.first ζ U*((f.i:ℂ_[p])+f.chart ζ U*f.k)=1-U ∧
    f.first ζ U*((f.j:ℂ_[p])+f.chart ζ U*f.l)=ζ-ζ^2*U := by
  simp only [chart,mul_add,← mul_assoc,mul_div_cancel₀ _ he.ne]
  exact f.coordinates ζ U

theorem int_bound (p : Nat.Primes) (i : ℤ) : ‖(i:ℂ_[p])‖ ≤ 1 := by
  have h := (JBound.intCast (p:=p.val) i).val.coe
  simpa [PadicComplex.coe_eq,VBound] using h

theorem primitive (hs : VBound p.val s 0) :
    max ‖(f.i:ℂ_[p])+s*f.k‖ ‖(f.j:ℂ_[p])+s*f.l‖ = 1 := by
  have low (a b : ℤ) : ‖(a:ℂ_[p])+s*b‖ ≤ 1 := by
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_mul]
    exact max_le (int_bound p a) ((mul_le_of_le_one_right (norm_nonneg _)
      (int_bound p b)).trans (by simpa [VBound] using hs))
  refine le_antisymm (max_le (low f.i f.k) (low f.j f.l)) ?_
  have h := IsUltrametricDist.norm_add_le_max
    (((f.i:ℂ_[p])+s*f.k)*f.l) (-(((f.j:ℂ_[p])+s*f.l)*f.k))
  rw [← sub_eq_add_neg,f.normal_det s,norm_one,norm_neg,norm_mul,norm_mul] at h
  exact h.trans (max_le_max
    (mul_le_of_le_one_right (norm_nonneg _) (int_bound p f.l))
    (mul_le_of_le_one_right (norm_nonneg _) (int_bound p f.k)))

/-- The exponent e recorded by Row is exactly the common finite content
of the *original* two coordinates. It is independent of the chart. -/
theorem content (he : VExact p.val (f.first ζ U) e)
    (hs : VBound p.val (f.chart ζ U) 0) :
    max ‖1-U‖ ‖ζ-ζ^2*U‖ = (p.val:ℝ)^(-e) := by
  obtain ⟨h1,h2⟩ := f.representative he
  rw [← h1,← h2,norm_mul,norm_mul,← mul_max_of_nonneg _ _ (norm_nonneg _),
    f.primitive hs,mul_one]
  exact he

theorem log_content (he : VExact p.val (f.first ζ U) e)
    (hs : VBound p.val (f.chart ζ U) 0) :
    -Real.log (max ‖1-U‖ ‖ζ-ζ^2*U‖) = e * Real.log p.val := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  rw [f.content he hs,Real.log_rpow hp]
  ring

end Padic
end
end Fontaine93.Flag

#print axioms Fontaine93.Flag.metric_det
#print axioms Fontaine93.Flag.metric_formula
#print axioms Fontaine93.Flag.height
#print axioms Fontaine93.Flag.height_pos
#print axioms Fontaine93.Flag.inverse
#print axioms Fontaine93.Flag.shifted
#print axioms Fontaine93.Flag.representative
#print axioms Fontaine93.Flag.primitive
#print axioms Fontaine93.Flag.content

#print axioms Fontaine93.Flag.metric_complex
#print axioms Fontaine93.Flag.log_content
