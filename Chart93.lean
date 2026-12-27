import Jet93

/-! Supplemental chart checks for 3. The four-term scaling lemma uses the
fixed sign pattern x−y+z−w, so the coefficient of Y² in the argument at
the close root is written as −(−3) rather than +3. -/
namespace Chart93
open Jet93
noncomputable section
variable {K : Type*} [Field K] {v : Depth K} {L : K → K}

/-- H=W/ε and Y=U/ω−1. All bracket choices are permitted. -/
theorem close_Y (hr : LogRule v L) (hf : FourRule v L)
    {H Y : K} {m : ℝ} (hm : 3 ≤ m)
    (hy : Y ≠ 0) (hh : H ≠ 0) (h3 : (3:K) ≠ 0)
    (hY : v.atLeast Y (m-1)) (hH : v.Exact H m)
    (hthree : v.Exact 3 1) (hminus : v.atLeast (-3) 1)
    (hu : v.Exact (1+Y) 0)
    (h3d : v.atLeast (3*L 3) 0) (hmd : v.atLeast ((-3)*L (-3)) 0)
    (hd : v.atLeast (H*L H) (m-1))
    (he : 3*Y+3*Y^2+Y^3=H) : v.atLeast (Y*L Y) (m-2) := by
  have y₂ := v.mul hY hY
  rw [← sq] at y₂
  have x := v.weak (v.mul hthree.1 hY) (show m ≤ 1+(m-1) by linarith)
  have y := v.weak (v.mul hminus y₂) (show m ≤ 1+(m-1+(m-1)) by linarith)
  have z := v.weak (v.cubed hY) (show m ≤ 3*(m-1) by linarith)
  have eq : 3*Y-(-3)*Y^2+Y^3-H=0 := by linear_combination he
  have h := scale_four hr hf (mul_ne_zero h3 hy)
    (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 hy))
    (pow_ne_zero 3 hy) hh hh x y z hH.1 hH eq
  have ex := v.mul x (hr h3 hy)
  have ey := v.mul y (v.add (hr (neg_ne_zero.mpr h3) (pow_ne_zero 2 hy)) (log_two hr hy))
  have ez := v.mul z (log_three v L hr hy)
  have aux := v.add (v.weak (v.sub h (v.weak (v.add (v.sub ex ey) ez) (by linarith)))
    (show m-1 ≤ m by linarith)) hd
  have step := v.add (v.sub aux (v.weak (v.mul h3d hY) (by linarith)))
    (v.weak (v.mul hmd y₂) (by linarith))
  have hh' := v.exact_mul hthree (v.sq_exact hu)
  apply v.exact_cancel hh'
  rw [show 1+2*0+(m-2) = m-1 by ring]
  convert step using 1
  ring

theorem log_factor (hr : LogRule v L) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : v.atLeast (L x) (-1)) (hk : v.atLeast (L y) (-1)) :
    v.atLeast (L (x*y)) (-1) := by
  have h := v.add (v.add (v.weak (hr hx hy) (show (-1:ℝ) ≤ 0 by norm_num)) hl) hk
  convert h using 1
  ring

theorem log_quotient (hr : LogRule v L) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : v.atLeast (L x) (-1)) (hk : v.atLeast (L y) (-1)) :
    v.atLeast (L (x/y)) (-1) := by
  have e := hr hy (div_ne_zero hx hy)
  rw [mul_div_cancel₀ _ hy] at e
  have h := v.sub (v.sub hl hk) (v.weak e (show (-1:ℝ) ≤ 0 by norm_num))
  convert h using 1
  ring

/-- Write s=(ρ/cω)·(ωY)/a. Here cω is the scalar for a primitive
representative of the flag, and a the first flag coefficient of L(U). -/
theorem close_chart (hr : LogRule v L) {ρ C ω Y a : K} {c : ℝ}
    (hρ : ρ ≠ 0) (hC : C ≠ 0) (hω : ω ≠ 0) (hY : Y ≠ 0) (ha : a ≠ 0)
    (lρ : v.atLeast (L ρ) (-1)) (lC : v.atLeast (L C) (-1))
    (lω : v.atLeast (L ω) (-1)) (lY : v.atLeast (L Y) (-1))
    (la : v.atLeast (L a) (-1))
    (hs : v.atLeast ((ρ/C)*(ω*Y)/a) c) :
    v.atLeast (((ρ/C)*(ω*Y)/a)*L ((ρ/C)*(ω*Y)/a)) (c-1) := by
  have x := div_ne_zero hρ hC
  have y := mul_ne_zero hω hY
  have hx := log_quotient hr hρ hC lρ lC
  have hy := log_factor hr hω hY lω lY
  have h := log_quotient hr (mul_ne_zero x y) ha (log_factor hr x y hx hy) la
  exact v.weak (v.mul hs h) (by linarith)

/-- Where 1−U is a unit, bound the logarithmic coefficient after multiplying
it by the value. The coefficient of 1−U need not have positive depth. -/
theorem unit_denominator (hr : LogRule v L) {U A : K} {d : ℝ}
    (hu : U ≠ 0) (ha : A ≠ 0) (ha' : v.Exact A 0)
    (hx : v.atLeast U 0) (hd : d ≤ 0)
    (hdu : v.atLeast (U*L U) d) (hda : v.atLeast (A*L A) d) :
    v.atLeast ((U/A)*L (U/A)) d := by
  have hq := hr ha (div_ne_zero hu ha)
  rw [mul_div_cancel₀ _ ha] at hq
  have h₁ : v.atLeast (L A) d := by simpa using ha'.2 hda
  have j := v.sub (v.sub hdu (v.weak (v.mul hx h₁) (by linarith)))
    (v.weak (v.mul hx hq) (by linarith))
  apply v.exact_cancel ha'
  rw [zero_add,← mul_assoc,mul_div_cancel₀ _ ha]
  convert j using 1
  ring

/-- s=(ζ−1)+ρ·u with u=U/(1−U). e is the allowed derivative loss. -/
theorem ordinary_chart (hr : LogRule v L) {ρ u s a : K} {e : ℝ}
    (he : 1/2 ≤ e) (hρ : ρ ≠ 0) (hu : u ≠ 0) (hrho : v.atLeast ρ (1/2))
    (hu₀ : v.atLeast u 0) (hdu : v.atLeast (u*L u) (-e-1/2))
    (hdr : v.atLeast (ρ*L ρ) (-1/2)) (hda : v.atLeast (a*L a) (-1/2))
    (herr : v.atLeast (s*L s-a*L a-ρ*u*L (ρ*u)) 0) :
    v.atLeast (s*L s) (-e) := by
  have p := v.mul (v.mul hrho hu₀) (hr hρ hu)
  have q := v.add (v.weak (v.mul hdr hu₀) (show -e ≤ -1/2+0 by linarith))
    (v.weak (v.mul hrho hdu) (by linarith))
  have h := v.add (v.add (v.weak herr (show -e ≤ 0 by linarith))
    (v.weak hda (by linarith))) (v.add q (v.weak p (by linarith)))
  convert h using 1
  ring

end
end Chart93
