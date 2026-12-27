import FontaineFamily93

/-! A concrete chart through the long flag at three, with a unit
denominator. The cube-root and logarithmic rules use the Beal dual map. -/
namespace TernaryChart93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {x y ζ ε ω t U : ℂ_[p]} {τ d : ℝ}

theorem three (hp : p.val = 3) : VExact p.val (3:ℂ_[p]) 1 := by
  have u := (VExact.prime (p:=p.val) Nat.prime_three).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,ite_eq_left hp] using u

theorem two (hp : p.val = 3) : VExact p.val (2:ℂ_[p]) 0 := by
  have u := (VExact.prime (p:=p.val) Nat.prime_two).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,
    ite_eq_right (by omega : p.val ≠ 2)] using u

theorem rho (hp : p.val = 3) (hz : ζ^2+ζ+1=0) :
    VExact p.val (ζ-ζ^2) (1/2) := by
  have h : VExact p.val ((ζ-ζ^2)^2) 1 := by
    rw [show (ζ-ζ^2)^2 = -3 by linear_combination (ζ^2-3*ζ+3)*hz]
    exact (three hp).neg
  simpa using h.of_pow (by decide)

theorem zetaDiff (hp : p.val = 3) (hz : ζ^2+ζ+1=0) :
    VExact p.val (ζ-1) (1/2) := by
  have h : VExact p.val ((ζ-1)^2) 1 := by
    rw [show (ζ-1)^2 = -3*ζ by linear_combination hz]
    simpa using (three hp).neg.mul (zetaUnit hz)
  simpa using h.of_pow (by decide)

/-- An integral argument and a coefficient bounded at the indicated depth. -/
def Bound (x : ℂ_[p]) (d : ℝ) := VBound p.val x 0 ∧ VBound p.val (F.D x) d

namespace Bound
variable {F}

theorem weaken (hx : Integral F x) (hd : d ≤ 0) : Bound F x d :=
  ⟨hx.1,hx.2.mono hd⟩

theorem add (hx : Bound F x d) (hy : Bound F y d) (hd : d ≤ 0) : Bound F (x+y) d := by
  refine ⟨hx.1.add hy.1,?_⟩
  simpa using (((add_err F hx.1 hy.1).mono hd).add hy.2).add hx.2

theorem sub (hx : Bound F x d) (hy : Bound F y d) (hd : d ≤ 0) : Bound F (x-y) d := by
  refine ⟨hx.1.sub hy.1,?_⟩
  have h := add_err F (hx.1.sub hy.1) hy.1
  rw [sub_add_cancel] at h
  apply ((hx.2.sub hy.2).sub (h.mono hd)).congr
  ring

theorem mul (hx : Bound F x d) (hy : Bound F y d) (hd : d ≤ 0) : Bound F (x*y) d := by
  have hv : VBound p.val (x*y) 0 := by simpa using hx.1.mul hy.1
  have err : VBound p.val (F.D (x*y)-x*F.D y-y*F.D x) 0 := by
    have q := F.D_mul x y
    rw [← norm_mul] at q
    exact q.trans hv
  have h1 : VBound p.val (x*F.D y) d := by simpa using hx.1.mul hy.2
  have h2 : VBound p.val (y*F.D x) d := by simpa using hy.1.mul hx.2
  exact ⟨hv, by simpa using ((err.mono hd).add h2).add h1⟩

theorem squared (hx : Bound F x d) (hd : d ≤ 0) : Bound F (x^2) d := by
  rw [sq]; exact hx.mul hx hd

end Bound

theorem zetaBound (hp : p.val = 3) (hz : ζ^2+ζ+1=0) :
    Bound F ζ (-1/2) := by
  have hv := (zetaUnit hz).bound
  have hh : VBound p.val (ζ*ζ) 0 := by simpa using hv.mul hv
  have err : VBound p.val (F.D (ζ*ζ)-ζ*F.D ζ-ζ*F.D ζ) 0 := by
    have q := F.D_mul ζ ζ
    rw [← norm_mul] at q
    exact q.trans hh
  have e := add_err F hh hv
  rw [show ζ*ζ+ζ = -1 by linear_combination hz] at e
  have h : VBound p.val (F.D (-1)) 0 := by simpa using intD F (-1)
  have h0 : VBound p.val ((ζ-ζ^2)*F.D ζ) 0 := by
    apply ((h.sub e).sub err).congr
    linear_combination -F.D ζ * hz
  refine ⟨hv,?_⟩
  apply (rho hp hz).cancel_left
  rwa [show (1/2:ℝ)+(-1/2)=0 by ring]

theorem unitDenom (hu : U^3=t) (ht : VBound p.val U 0)
    (h : VExact p.val (t-1) 0) : VExact p.val (1-U) 0 := by
  have e : t-1=(U-1)*(U^2+U+1) := by rw [← hu]; ring
  rw [e] at h
  obtain ⟨r,hr⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul h.ne)
  have h1 : VBound p.val (1:ℂ_[p]) 0 := VExact.one.bound
  have h2 : VBound p.val (U^2) 0 := by rw [sq]; simpa using ht.mul ht
  have l := hr.bound_iff.mp (ht.sub h1)
  have v := h.bound_iff.mp (hr.bound.mul ((h2.add ht).add h1))
  rw [show r=0 by linarith] at hr
  simpa only [neg_sub] using hr.neg

theorem cubeD (hp : p.val = 3) (hτ : 0 ≤ τ) (ht : VExact p.val t τ)
    (hd : VBound p.val (F.D t) 0) (hu : U^3=t) :
    VExact p.val U (τ/3) ∧ Bound F U (-1-2*τ/3) := by
  subst t
  have hv : VExact p.val U (τ/3) := by simpa using ht.of_pow (by decide)
  have j := Jet93.cube_transfer (logRule F) hv.ne (exactDepth (three hp))
    (exactDepth hv) (show 0 ≤ 3*(τ/3) by linarith) (by rw [mul_logD]; exact hd)
  rw [mul_logD] at j
  refine ⟨hv,hv.bound.mono (by linarith),?_⟩
  rwa [show (-1-2*τ/3) = 0-1-2*(τ/3) by ring]

def longFlag : Flag := ⟨1,1,0,1,by decide⟩

theorem longFormula (ζ : ℂ_[p]) (h : 1-U ≠ 0) :
    longFlag.chart ζ U = (ζ-1)+(ζ-ζ^2)*(U/(1-U)) := by
  simp only [Flag.chart,Flag.first,Flag.second,longFlag,Int.cast_one,Int.cast_zero,
    mul_one,mul_zero,sub_zero,one_mul]
  field_simp
  ring

theorem ordinary (hp : p.val = 3) (hz : ζ^2+ζ+1=0) (hτ : 0 ≤ τ)
    (ht : VExact p.val t τ) (hd : VBound p.val (F.D t) 0)
    (h : VExact p.val (t-1) 0) (hu : U^3=t) :
    ∃ f : Flag, f.form=3 ∧ VExact p.val (f.first ζ U) 0 ∧
      VBound p.val (f.chart ζ U) (1/2) ∧
      VBound p.val (F.D (f.chart ζ U)) (-1/2-2*τ/3) := by
  obtain ⟨hv,hb⟩ := cubeD F hp hτ ht hd hu
  have ha := unitDenom hu hb.1 h
  have h0 : -1-2*τ/3 ≤ 0 := by linarith
  have h1 := (Bound.weaken (integralOne F) h0).sub hb h0
  have du := Chart93.unit_denominator (logRule F) hv.ne ha.ne (exactDepth ha) hb.1 h0
    (by rw [mul_logD]; exact hb.2) (by rw [mul_logD]; exact h1.2)
  rw [mul_logD] at du
  have u : VBound p.val (U/(1-U)) 0 := by simpa using hb.1.div ha
  have zi := zetaBound F hp hz
  have da := (zi.sub (Bound.weaken (integralOne F) (by norm_num)) (by norm_num)).2
  have dr := (zi.sub (zi.squared (by norm_num)) (by norm_num)).2
  have r := rho hp hz
  have a := zetaDiff hp hz
  have ru : VBound p.val ((ζ-ζ^2)*(U/(1-U))) (1/2) := by simpa using r.bound.mul u
  have er := add_err F (a.bound.mono (by norm_num : (0:ℝ) ≤ 1/2))
    (ru.mono (by norm_num : (0:ℝ) ≤ 1/2))
  refine ⟨longFlag,by decide,by simpa [Flag.first,longFlag] using ha,?_⟩
  rw [longFormula ζ ha.ne]
  refine ⟨a.bound.add ru,?_⟩
  rw [show -1/2-2*τ/3 = -(1/2+2*τ/3) by ring,← mul_logD F]
  apply Chart93.ordinary_chart (logRule F) (by linarith) r.ne (div_ne_zero hv.ne ha.ne)
    r.bound u
  · rw [mul_logD,show -(1/2+2*τ/3)-1/2 = -1-2*τ/3 by ring]
    exact du
  · rw [mul_logD]
    exact dr
  · rw [mul_logD]
    exact da
  · simp only [mul_logD]
    exact er

end
end TernaryChart93
#print axioms TernaryChart93.zetaBound
#print axioms TernaryChart93.unitDenom
#print axioms TernaryChart93.cubeD
#print axioms TernaryChart93.ordinary
