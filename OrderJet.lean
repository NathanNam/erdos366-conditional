import HarmonicTwo

/- A common jet estimate for low-order coefficients at primes away from 3. -/
namespace OrderJet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false

variable {p : Nat.Primes} {w C s : PadicAlgCl p.val} {e a b k : ℝ}

private lemma proxy_eq (hk : 0 ≤ k) (j : Jet p.val) {x y : PadicAlgCl p.val}
    (hx : VExact p.val x a) (hy : VExact p.val y b)
    (hw : VExact p.val w 0) (hc : JExact C e (e-k))
    (eq : x*y^3=C*w^3) (depth : a+3*b=e) :
    VBound p.val ((y : ℂ_[p.val])^3*j.D x+
      3*x*(y : ℂ_[p.val])^2*j.D y - 3*C*(w : ℂ_[p.val])^2*j.D w) (e-k) := by
  have left := (j.proxy hx.bound).mul ((j.proxy hy.bound).pow 3)
  have right := (j.proxy hc.val.bound).mul ((j.proxy hw.bound).pow 3)
  rw [eq] at left
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, mul_zero, add_zero] at left right
  rw [depth] at left
  have t := (hw.coe.pow 3).bound.mul (hc.der j)
  rw [mul_zero,zero_add] at t
  apply (((right.err.sub left.err).mono (by linarith : e-k ≤ e)).add t).congr
  simp only [PadicComplex.coe_eq,map_pow]
  ring

private lemma replace (hk : 0 ≤ k) (j : Jet p.val) {x y : PadicAlgCl p.val}
    (hx : VExact p.val x a) (hy : VExact p.val y b)
    (hw : VExact p.val w 0) (hc : JExact C e (e-k))
    (eq : x*y^3=C*w^3) (depth : a+3*b=e) (d : ℂ_[p.val])
    (dx : VBound p.val (j.D x-d) (a-k))
    (dy : VBound p.val (j.D y-d) (b-k))
    (dw : VBound p.val (j.D w-d) 0) :
    VBound p.val
      (((y : ℂ_[p.val])^3 + 3*x*(y : ℂ_[p.val])^2 - 3*C*(w : ℂ_[p.val])^2)*d)
      (e-k) := by
  have main := proxy_eq hk j hx hy hw hc eq depth
  have c3 : VBound p.val (3:ℂ_[p.val]) 0 := by
    simpa only [Nat.cast_ofNat] using VBound.natCast (K:=ℂ_[p.val]) (p:=p.val) 3
  have A := ((hy.coe.pow 3).bound.mul dx)
  have B := (((c3.mul hx.coe.bound).mul (hy.coe.pow 2).bound).mul dy)
  have D := (((c3.mul hc.val.coe.bound).mul (hw.coe.pow 2).bound).mul dw)
  push_cast at A B D
  apply (((main.sub (A.mono (by linarith))).sub (B.mono (by linarith))).add
    (D.mono (by linarith))).congr
  ring

private lemma common (hk : 0 ≤ k) {m : ℝ}
    (hx : VExact p.val (w-s) a) (hy : VExact p.val (w+3*s) b)
    (hw : VExact p.val w 0) (hc : JExact C e (e-k))
    (eq : (w-s)*(w+3*s)^3=C*w^3) (depth : a+3*b=e)
    (h1 : VExact p.val (w-3*s) m)
    (j : Jet p.val) (d : ℂ_[p.val])
    (dx : VBound p.val (j.D (w-s)-d) (a-k))
    (dy : VBound p.val (j.D (w+3*s)-d) (b-k))
    (dw : VBound p.val (j.D w-d) 0) :
    VBound p.val d (a+b-k-2*m) := by
  have h := hw.coe.bound.mul (replace hk j hx hy hw hc eq depth d dx dy dw)
  apply ((hy.coe.pow 2).mul (h1.coe.pow 2)).cancel_left
  norm_num only [Nat.cast_ofNat]
  rw [show 2*b+2*m+(a+b-k-2*m)=0+(e-k) by linarith]
  apply h.congr
  have he := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] at he ⊢
  linear_combination -3*d*he




theorem proxy_bound {m : ℝ} (hs : JExact s 0 0)
    (hw : VExact p.val w 0)
    (hx : VExact p.val (w-s) a) (hy : VExact p.val (w+3*s) b)
    (h1 : VExact p.val (w-3*s) m) (h4 : JBound (4*s) (b-1) (b-1))
    (hc : JExact C e (e-1)) (eq : (w-s)*(w+3*s)^3=C*w^3)
    (dep : a+3*b=e) (ha : b-1 ≤ a) (hb : 0 ≤ a) :
    JBound (w-s) a (a+b-1-2*m) := by
  refine ⟨hx.bound,?_⟩
  intro j
  have dy := j.add_err (hx.bound.mono ha) h4.val
  rw [show w-s+4*s = w+3*s by ring] at dy
  have dw := j.add_err (hx.bound.mono hb) hs.val.bound
  rw [sub_add_cancel] at dw
  exact common (by norm_num) hx hy hw hc eq dep h1 j (j.D (w-s))
    (by rw [sub_self]; exact VBound.zero) (by simpa using dy.add (h4.der j))
    (by simpa using dw.add (hs.der j))

theorem inactive_test {m q : ℝ} (hs : JExact s 0 0) (hp : p.val ≠ 3) (hm : m ≤ 0) (ha : 0 ≤ a)
    (hw : VExact p.val w 0)
    (hx : JBound (w-s) a m) :
    hex.Local p q w m := by
  have j := (hx.mono ha le_rfl).add (hs.bound.mono le_rfl hm)
  rw [sub_add_cancel] at j
  refine Local.inactive (m:=0) (D:=-m) (by simpa using j.exact hw) (by linarith) ?_
  norm_num [vd,wild,n,hp]
  exact hm


theorem vals (hs : JExact s 0 0) (hw : VExact p.val w 0) (hp : p.val ≠ 3)
    (hc : JExact C e (e-1)) (eq : (w-s)*(w+3*s)^3=C*w^3) :
    ∃ a b, VExact p.val (w-s) a ∧ VExact p.val (w+3*s) b ∧
    a+3*b=e ∧ 0 ≤ a ∧ 0 ≤ b := by
  have h3 : VExact p.val (3*s:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right hp, Nat.cast_ofNat,zero_add] using
      (VExact.prime (p:=p.val) Nat.prime_three).mul hs.val
  have nn := mul_ne_zero hc.val.ne (pow_ne_zero 3 hw.ne)
  rw [← eq] at nn
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul nn)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (show w+3*s ≠ 0 from fun hz => nn
    (by rw [hz,zero_pow (by decide),mul_zero]))
  have h := ha.mul (hb.pow 3)
  rw [eq] at h
  have c := h.unique (hc.val.mul (hw.pow 3))
  norm_num at c
  refine ⟨a,b,ha,hb,c,ha.bound_iff.mp (hw.bound.sub hs.val.bound),
    hb.bound_iff.mp (hw.bound.add h3.bound)⟩


theorem binary_low (hp : p.val=2) (hs : JExact s 0 0)
    (low : e=3 ∨ e=5 ∨ e=6) (hw : VExact p.val w 0)
    (hc : JExact C e (e-1)) (eq : (w-s)*(w+3*s)^3=C*w^3) (q : ℝ) :
    hex.Local p q w (if e=3 then -1 else if e=5 then -1/2 else 0) := by
  obtain ⟨a,b,hx,hy,dep,ha,hb⟩ := vals hs hw (by omega) hc eq
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))
  have h4 : JExact (4*s) 2 1 := by
    have v := JExact.two_of h2
    have vv := (v.mul_loss v).mul_loss (hs.mono (by norm_num : (0:ℝ)-1 ≤ 0))
    norm_num at vv
    exact vv
  have ab : a=b := by
    by_contra h
    have d := hy.sub_of_ne hx (Ne.symm h)
    rw [show w+3*s-(w-s)=4*s by ring] at d
    have v := d.unique h4.val
    have f := min_le_left b a
    have t := min_le_right b a
    rcases low with t|t|t <;> linarith
  have h1 : VExact p.val (w-3*s) (if e=3 then a else 1) := by
    have v : VExact p.val (2*s) 1 := by simpa using h2.mul hs.val
    split
    · have h := hx.sub_of_lt v.bound (by linarith)
      rwa [show w-s-2*s=w-3*s by ring] at h
    · have h := v.neg.add_of_lt hx.bound (by rcases low with t|t|t <;> first | contradiction | linarith)
      rwa [show -(2*s)+(w-s)=w-3*s by ring] at h
  have j := proxy_bound hs hw hx hy h1 (h4.bound.mono
    (by rcases low with t|t|t <;> linarith) (by rcases low with t|t|t <;> linarith))
    hc eq dep (by linarith) ha
  apply inactive_test hs (by omega) (by split_ifs <;> norm_num) ha hw
  apply j.mono le_rfl
  split_ifs <;> rcases low with t|t|t <;> first | contradiction | linarith

end
end OrderJet
