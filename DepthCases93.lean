import Jet93

/-! Case analysis for the depths of roots. All valuations are normalized by
v(p)=1.  The premises are the indicated necessary conditions on depths. -/
namespace DepthCases93
noncomputable section

/-- Necessary condition when v(u−v)=a and the two valuations are h,r. -/
def Difference (a h r : ℝ) : Prop :=
   (h=r ∧ h≤a) ∨ (h=a ∧ a≤r) ∨ (r=a ∧ a≤h)

theorem two_root {h r k : ℝ} (hv : Difference 2 h r) (hk : h+3*r=k) :
    (k ≤ 8 ∧ h=k/4 ∧ r=k/4) ∨
    (8 < k ∧ ((h=k-6 ∧ r=2) ∨ (h=2 ∧ r=(k-2)/3))) := by
  rcases le_or_gt k 8 with hle|hgt
  · left
    refine ⟨hle,?_⟩
    rcases hv with g|g|g <;> constructor <;> linarith
  · right
    refine ⟨hgt,?_⟩
    rcases hv with g|g|g
    · linarith
    · right; constructor <;> linarith
    · left; constructor <;> linarith

theorem odd_root {h r m : ℝ} (hv : Difference 0 h r) (he : h+3*r=m)
    (hm : 3 ≤ m) : (h=m ∧ r=0) ∨ (h=0 ∧ r=m/3) := by
  rcases hv with g|g|g
  · linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith

/-- The product at a signed root gives the sum of the four depths. -/
theorem one_deep {x y z w hi lo : ℝ} (h : lo < hi)
    (hx : x=hi ∨ x=lo) (hy : y=hi ∨ y=lo) (hz : z=hi ∨ z=lo)
    (hw : w=hi ∨ w=lo) (hs : x+y+z+w=hi+3*lo) :
    (x=hi ∧ y=lo ∧ z=lo ∧ w=lo) ∨ (x=lo ∧ y=hi ∧ z=lo ∧ w=lo) ∨
    (x=lo ∧ y=lo ∧ z=hi ∧ w=lo) ∨ (x=lo ∧ y=lo ∧ z=lo ∧ w=hi) := by
  rcases hx with rfl|rfl <;> rcases hy with e|e <;> rcases hz with f|f <;>
    rcases hw with g|g <;> simp only [e,f,g] at * <;> first | linarith | simp

/-- A minimal valuation in a zero sum cannot occur exactly once. -/
def NoUnique (a b c d : ℝ) : Prop :=
  ¬(a < b ∧ a < c ∧ a < d) ∧ ¬(b < a ∧ b < c ∧ b < d) ∧
  ¬(c < a ∧ c < b ∧ c < d) ∧ ¬(d < a ∧ d < b ∧ d < c)

theorem all_nonunit {τ χ : ℝ} (hX : 1 ≤ χ)
    (h : NoUnique (4*τ) (χ+3*τ) (2+2*τ) 3) : τ = 3/4 := by
  apply le_antisymm
  · by_contra! hu
    exact h.2.2.2 ⟨by linarith,by linarith,by linarith⟩
  · by_contra! hu
    exact h.1 ⟨by linarith,by linarith,by linarith⟩

theorem unit_X {τ : ℝ} (ht : 0 ≤ τ)
    (h : NoUnique (4*τ) (0+3*τ) (2+2*τ) 3) : τ = 0 ∨ τ = 1 := by
  rcases ht.eq_or_lt with e|e
  · exact Or.inl e.symm
  right
  apply le_antisymm
  · by_contra! hu
    exact h.2.2.2 ⟨by linarith,by linarith,by linarith⟩
  · by_contra! hu
    exact h.2.1 ⟨by linarith,by linarith,by linarith⟩

theorem one_unit {x y z w : ℝ}
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) (hz : z=0 ∨ z=1)
    (hw : w=0 ∨ w=1) (hs : x+y+z+w=3) :
    (x=0 ∧ y=1 ∧ z=1 ∧ w=1) ∨ (x=1 ∧ y=0 ∧ z=1 ∧ w=1) ∨
    (x=1 ∧ y=1 ∧ z=0 ∧ w=1) ∨ (x=1 ∧ y=1 ∧ z=1 ∧ w=0) := by
  rcases hx with e|e <;> rcases hy with f|f <;> rcases hz with g|g <;>
    rcases hw with i|i <;> simp only [e,f,g,i] at * <;> first | linarith | norm_num

/-- In the branch 3|A, use the known depths of t and t−ε. -/
theorem three_with_a {τ h r m : ℝ} (ht : τ=0 ∨ τ=1)
    (hw : Difference 0 τ h) (hv : Difference 1 τ r)
    (he : h+3*r=m+3*τ) :
    (τ=0 ∧ h=m ∧ r=0) ∨ (τ=1 ∧ h=0 ∧ r=1+m/3) := by
  rcases ht with e|e
  · left
    have h0 : r=0 := by rcases hv with g|g|g <;> linarith
    exact ⟨e,by linarith,h0⟩
  · right
    have h0 : h=0 := by rcases hw with g|g|g <;> linarith
    exact ⟨e,h0,by linarith⟩

/-- Covers a=0 outside 3 and a=1/2 at 3. -/
theorem nearest {x y z a m : ℝ} (hm : 3*a < m) (hs : x+y+z=m)
    (hxy : Difference a x y) (hxz : Difference a x z) (hyz : Difference a y z) :
    (x=m-2*a ∧ y=a ∧ z=a) ∨ (y=m-2*a ∧ x=a ∧ z=a) ∨
    (z=m-2*a ∧ x=a ∧ y=a) := by
  by_cases h : a < x
  · left
    have hy : y = a := by rcases hxy with g|g|g <;> linarith
    have hz : z = a := by rcases hxz with g|g|g <;> linarith
    exact ⟨by linarith,hy,hz⟩
  by_cases g : a < y
  · right; left
    have hx : x = a := by rcases hxy with t|t|t <;> linarith
    have hz : z = a := by rcases hyz with t|t|t <;> linarith
    exact ⟨by linarith,hx,hz⟩
  right; right
  have hh : a < z := by linarith
  have hx : x = a := by rcases hxz with t|t|t <;> linarith
  have hy : y = a := by rcases hyz with t|t|t <;> linarith
  exact ⟨by linarith,hx,hy⟩

/- Algebraic identities used for the charts and the roots. -/
section
variable {K : Type*} [Field K]
theorem determinant (U ω ζ : K) :
   (1-U)*(ζ-ζ^2*ω)-(ζ-ζ^2*U)*(1-ω)=(ζ-ζ^2)*(ω-U) := by ring

theorem conjugate (U ζ : K) (h : U ≠ 0) :
    -U*(1-U⁻¹) = 1-U ∧ -U*(ζ-ζ^2*U⁻¹) = ζ^2-ζ*U := by
  constructor <;> field_simp <;> ring

theorem orthogonality (ζ : K) (h : ζ^2+ζ+1=0) :
    2 + ζ + ζ + 2*ζ^2=0 := by linear_combination 2*h

theorem three_chart (U ζ : K) (h : 1-U ≠ 0) :
    (ζ-ζ^2*U)/(1-U)-1 = (ζ-1)+(ζ-ζ^2)*(U/(1-U)) := by field_simp; ring

theorem reduced (y X : K) : (3*y)^4-8*X*(3*y)^3+18*(3*y)^2-27 =
    27*(3*y^4-8*X*y^3+6*y^2-1) := by ring

theorem gap (t X : K) :
    (t^2-1)*(t^2-9)^3-64*(X^2-1)*t^6 =
      (t^4-8*X*t^3+18*t^2-27)*(t^4+8*X*t^3+18*t^2-27) := by ring

theorem quartic_derivative (t X : K) :
    t*(4*t^3-24*X*t^2+36*t)-(t^2-9)^2 =
      3*(t^4-8*X*t^3+18*t^2-27) := by ring
end
end
end DepthCases93
