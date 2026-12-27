import ThreeMarked
import OAI.NumberTheory.Beal.Numerics

/- Prime 3 estimates for a quartic with an arbitrary algebraic coefficient.
   The marked proof uses the proxy calculus of ThreeMarked with the same
   local equations. The unmarked proof treats both square-root cases at once. -/

namespace OcticThree
open Three366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {p : Nat.Primes} {z : ℤ} {w C s : PadicAlgCl p.val}
  {m a b t r : ℝ}

private lemma depths (hp : p.val = 3) (hs : JExact s 0 0)
    (hm : 3 ≤ m) (hc : VExact p.val C m) (hw : VExact p.val w t)
    (eq : (w-s)*(w+3*s)^3 = C*w^3) :
    (t=0 ∧ VExact p.val (w-s) m ∧ VExact p.val (w+3*s) 0) ∨
    (t=1 ∧ VExact p.val (w-s) 0 ∧ VExact p.val (w+3*s) (1+m/3)) := by
  have k : VExact p.val (3*s) 1 := by simpa using (coeff3 hp).val.mul hs.val
  have ne := mul_ne_zero hc.ne (pow_ne_zero 3 hw.ne)
  rw [← eq] at ne
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (show w+3*s ≠ 0 from
    fun e => ne (by rw [e,zero_pow (by decide),mul_zero]))
  have h := ha.mul (hb.pow 3)
  rw [eq] at h
  have rel := h.unique (hc.mul (hw.pow 3))
  push_cast at rel
  rcases lt_trichotomy t 0 with ht|ht|ht
  · have := ha.unique (hw.sub_of_lt hs.val.bound ht)
    have := hb.unique (hw.add_of_lt k.bound (by linarith))
    linarith
  · have e := hb.unique (hw.add_of_lt k.bound (by linarith))
    refine Or.inl ⟨ht,?_,?_⟩
    · rwa [show m=a by linarith]
    · rwa [show (0:ℝ)=b by linarith]
  · have e := ha.unique (hw.sub_of_ne hs.val ht.ne')
    rw [min_eq_right ht.le] at e
    rcases lt_trichotomy t 1 with lt|lt|lt
    · have := hb.unique (hw.add_of_lt k.bound lt)
      linarith
    · refine Or.inr ⟨lt,?_,?_⟩
      · rwa [← e]
      · rwa [show 1+m/3=b by linarith]
    · have := hb.unique (hw.add_of_ne k lt.ne')
      rw [min_eq_right lt.le] at this
      linarith

private lemma linear (j : Jet p.val) {x y : PadicAlgCl p.val}
    (hx : VExact p.val x a) (hy : VExact p.val y b)
    (hw : VExact p.val w t) (hc : JExact C m (m-1))
    (eq : x*y^3=C*w^3) (depth : a+3*b=m+3*t) :
    VBound p.val ((y : ℂ_[p.val])^3*j.D x+
      3*x*(y : ℂ_[p.val])^2*j.D y - 3*C*(w : ℂ_[p.val])^2*j.D w) (m+3*t-1) := by
  have left := (j.proxy hx.bound).mul ((j.proxy hy.bound).pow 3)
  have right := (j.proxy hc.val.bound).mul ((j.proxy hw.bound).pow 3)
  rw [eq] at left
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at left right
  rw [depth] at left
  have h := (hw.coe.pow 3).bound.mul (hc.der j)
  push_cast at h
  apply (((right.err.sub left.err).mono (by linarith : m+3*t-1 ≤ m+3*t)).add
    (h.mono (by linarith))).congr
  simp only [PadicComplex.coe_eq,map_pow]
  ring

private lemma substitute (hp : p.val = 3) (j : Jet p.val) {x y : PadicAlgCl p.val}
    (hx : VExact p.val x a) (hy : VExact p.val y b)
    (hw : VExact p.val w t) (hc : JExact C m (m-1))
    (eq : x*y^3=C*w^3) (dep : a+3*b=m+3*t) (d : ℂ_[p.val])
    (rx : VBound p.val ((y : ℂ_[p.val])^3*(j.D x-d)) r)
    (dy : VBound p.val (j.D y-d) 0) (dw : VBound p.val (j.D w-d) 0)
    (r0 : r ≤ m+3*t-1) (r1 : r ≤ 1+a+2*b) (r2 : r ≤ 1+m+2*t) :
    VBound p.val
      (((y : ℂ_[p.val])^3 + 3*x*(y : ℂ_[p.val])^2 - 3*C*(w : ℂ_[p.val])^2)*d) r := by
  have main := (linear j hx hy hw hc eq dep).mono r0
  have c3 : VBound p.val (3:ℂ_[p.val]) 1 := by
    simpa only [PadicComplex.coe_eq,map_ofNat] using (coeff3 hp).val.coe.bound
  have B := (((c3.mul hx.coe.bound).mul (hy.coe.pow 2).bound).mul dy)
  have D := (((c3.mul hc.val.coe.bound).mul (hw.coe.pow 2).bound).mul dw)
  push_cast at B D
  apply (((main.sub rx).sub (B.mono (by linarith))).add (D.mono (by linarith))).congr
  ring

private lemma diff (hp : p.val = 3) (hs : JExact s 0 0)
    (hw : VBound p.val w 0) (j : Jet p.val) :
    VBound p.val (j.D (w-s) - j.D w) 0 ∧
    VBound p.val (j.D (w+3*s) - j.D w) 0 := by
  have ss := (coeff3 hp).bound.mul hs.bound
  norm_num at ss
  have a := (j.proxy hw).sub (j.proxy hs.val.bound)
  have b := (j.proxy hw).add (j.proxy ss.der_val)
  exact ⟨by apply (a.err.sub (hs.der j)).congr; ring,
    by apply (b.err.add (ss.der j)).congr; ring⟩

private lemma unit_jet (hp : p.val=3) (hs : JExact s 0 0)
    (hm : 3 ≤ m) (hc : JExact C m (m-1)) (hw : VExact p.val w 0)
    (eq : (w-s)*(w+3*s)^3=C*w^3)
    (hx : VExact p.val (w-s) m) (hy : VExact p.val (w+3*s) 0) :
    JBound (w-s) m (m-1) := by
  have b := (((coeff3 hp).val.mul hx).mul (hy.pow 2))
  have c := (((coeff3 hp).val.mul hc.val).mul (hw.pow 2))
  have a := hy.pow 3
  push_cast at a b c
  have u := (a.add_of_lt b.bound (by linarith)).sub_of_lt c.bound (by linarith)
  rw [mul_zero] at u
  refine ⟨hx.bound,fun j => ?_⟩
  obtain ⟨dx,dy⟩ := diff hp hs hw.bound j
  have dw := dx.neg
  rw [neg_sub] at dw
  have d := dy.add dw
  rw [sub_add_sub_cancel] at d
  have h := substitute hp j hx hy hw hc eq (by ring) (j.D (w-s))
    (r:=m-1) (by rw [sub_self,mul_zero]; exact VBound.zero) d dw
    (by linarith) (by linarith) (by linarith)
  apply u.coe.cancel_left
  rw [zero_add]
  simpa only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] using h

private lemma other_jet (hp : p.val=3) (hs : JExact s 0 0)
    (hm : 3 ≤ m) (hc : JExact C m (m-1)) (hw : VExact p.val w 1)
    (eq : (w-s)*(w+3*s)^3=C*w^3)
    (hx : VExact p.val (w-s) 0) (hy : VExact p.val (w+3*s) (1+m/3)) :
    JExact w 1 0 := by
  have b := (((coeff3 hp).val.mul hx).mul (hy.pow 2))
  have c := (((coeff3 hp).val.mul hc.val).mul (hw.pow 2))
  have a := hy.pow 3
  push_cast at a b c
  have u := (b.add_of_lt a.bound (by linarith)).sub_of_lt c.bound (by linarith)
  rw [add_comm (3*(w-s)*(w+3*s)^2) _] at u
  refine ⟨hw,fun j => ?_⟩
  obtain ⟨dx,dy⟩ := diff hp hs (hw.bound.mono (by norm_num)) j
  have x := (hy.coe.pow 3).bound.mul dx
  simp only [Nat.cast_ofNat] at x
  have h := substitute hp j hx hy hw hc eq (by ring) (j.D w)
    (r:=1+0+2*(1+m/3)) (x.mono (by linarith)) dy
    (by rw [sub_self]; exact VBound.zero) (by linarith) (by linarith) (by linarith)
  apply u.coe.cancel_left
  rw [add_zero (1+0+2*(1+m/3))]
  simpa only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] using h


def rate (flag : Bool) : ℝ := if flag then 0.54997 else 0.25052

theorem marked_gain (hp : p.val = 3) (flag : Bool)
    (u : Fin 4 → PadicAlgCl p.val) (hn : ∀ i, u i ≠ 0)
    (hm : 3 ≤ m) (hc : JExact C m (m-1))
    (eq : ∀ i, (u i - ε flag)*(u i + 3*ε flag)^3 = C*(u i)^3)
    (v : VExact p.val (∏ i, (u i - ε flag)) m) :
    ∃ g : Fin 4 → ℝ, (∀ j, hex.Local p 3.87 (u j) (g j)) ∧
      ∑ j, g j = m*rate flag - 4 := by
  have hs := eps_jet p flag
  have nw (i) := vExact_padVal (hn i)
  have val (i) := depths hp hs hm hc.val (nw i) (eq i)
  obtain ⟨i,ux,rest⟩ := unique_branch (lo:=0) (hi:=m)
    (fun i => padVal (u i - ε flag)) (by linarith)
    (by simpa using sum4 v) (fun i => by
      rcases val i with hh|hh
      · exact Or.inr hh.2.1.padVal
      · exact Or.inl hh.2.1.padVal)
  have low : 3*rate flag ≤ score 3.87 (hex.weightLog flag) 3 2 := by
    cases flag <;> simp only [rate,Bool.false_eq_true,ite_true,ite_false,score,weightLog] <;> beal_num
  obtain ⟨c,d,pc,pd,d0,dc,good⟩ := benchmark (by norm_num) hm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) low
  apply Three366.marked hp flag (by norm_num) u i hm _ _ pc pd d0 dc good
  · rcases val i with ⟨t,x,y⟩|⟨_,x,_⟩
    · have a := nw i
      rw [t] at a
      exact unit_jet hp hs hm hc a (eq i) x y
    · linarith [x.padVal]
  · intro j hj
    rcases val j with ⟨_,x,_⟩|⟨t,x,y⟩
    · have x0 := rest j hj
      linarith [x.padVal]
    · have a := nw j
      rw [t] at a
      exact other_jet hp hs hm hc a (eq j) x y



private lemma coeff18 (hp : p.val = 3) : JBound (18:PadicAlgCl p.val) 2 1 := by
  have h := (JBound.natCast (p:=p.val) 2).mul ((coeff3 hp).mul (coeff3 hp)).bound
  norm_num at h
  exact h

private lemma coeff27 (hp : p.val = 3) : JExact (27:PadicAlgCl p.val) 3 3 := by
  have a := coeff3 hp
  have h : JExact ((3:PadicAlgCl p.val)^3) 3 3 := by
    refine ⟨by simpa using a.val.pow 3,fun j => ?_⟩
    have e := (j.proxy a.val.bound).pow 3
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_one] at e ⊢
    apply (e.der_iff le_rfl).mpr
    have k := (a.val.coe.bound.mul (a.val.coe.pow 2).bound).mul (a.der j)
    norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
    exact k
  norm_num at h
  exact h


/-- A unit coefficient in a signed flag forces the second factor to have
    precisely the valuation of the root, even when the root is not a unit. -/
private lemma exact_shift (hp : p.val = 3)
    (hs : VExact p.val s 0) (hw : VExact p.val w t)
    (hc : VExact p.val C 0) (eq : (w-s)*(w+3*s)^3 = C*w^3) :
    0 ≤ t ∧ t ≤ 1 ∧ VExact p.val (w+3*s) t := by
  have h3 : VExact p.val (3*s) 1 := by simpa using (coeff3 hp).val.mul hs
  have R := hc.mul (hw.pow 3)
  rw [← eq] at R
  push_cast at R
  have pos : 0 ≤ t := by
    by_contra! neg
    have l := (hw.sub_of_lt hs.bound neg).mul ((hw.add_of_lt h3.bound (by linarith)).pow 3)
    have k := l.unique R
    push_cast at k
    linarith
  have e : VExact p.val (w+3*s) t := by
    rcases pos.eq_or_lt with h|h
    · exact hw.add_of_lt h3.bound (by linarith)
    have a := hw.sub_of_ne hs h.ne'
    rw [min_eq_right pos] at a
    obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (show w+3*s ≠ 0 from
      fun e => R.ne (by rw [e,zero_pow (by decide),mul_zero]))
    have k := (a.mul (hb.pow 3)).unique R
    push_cast at k
    rwa [show t=b by linarith]
  have lo := e.bound.sub hw.bound
  rw [add_sub_cancel_left] at lo
  exact ⟨pos,h3.bound_iff.mp lo,e⟩

private lemma derivative (hp : p.val = 3) (h₀ : 0 ≤ t) (h₁ : t ≤ 1)
    (hw : VExact p.val w t) (hc : JBound C 0 0)
    (eq : w^4 + C*w^3 + 18*w^2 - 27 = 0)
    (v : VExact p.val (w^2-9) (2*t)) :
    JExact w t 0 := by
  refine ⟨hw,fun j => ?_⟩
  have d0 : j.Proxy C 0 0 := ⟨hc.der_val,by rw [sub_zero]; exact hc.der j⟩
  have d1 : j.Proxy 18 0 1 := ⟨(coeff18 hp).der_val,by rw [sub_zero]; exact (coeff18 hp).der j⟩
  have d2 : j.Proxy 27 0 3 := ⟨(coeff27 hp).val.bound,by rw [sub_zero]; exact (coeff27 hp).der j⟩
  have x := j.proxy hw.bound
  have h := ((((x.pow 4).mono (by push_cast; linarith : 3*t ≤ (4:ℕ)*t)).add
    ((d0.mul (x.pow 3)).mono (by push_cast; linarith))).add
    ((d1.mul (x.pow 2)).mono (by push_cast; linarith))).sub (d2.mono (by linarith))
  rw [eq] at h
  have D := (h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)
  have A := hw.coe.bound.mul D
  apply (v.coe.pow 2).cancel_left
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at A ⊢
  apply (A.mono (by linarith)).congr
  have f := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_pow,map_ofNat,map_sub,map_add,map_mul,map_zero] at f ⊢
  linear_combination -3*j.D w*f

theorem unmarked_gain (hp : p.val = 3) (hw : VExact p.val w t)
    {Y : PadicAlgCl p.val} (hy : JBound Y 0 0)
    (hu : VExact p.val (Y+1) 0 ∧ VExact p.val (Y-1) 0)
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) (q : ℝ) :
    hex.Local p q w (-1/2 - (2/3)*t) := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (show p.val ≠ 2 by omega)] using (VExact.two (p:=p.val))
  have h8 : VExact p.val (8:PadicAlgCl p.val) 0 := by
    have a := h2.pow 3
    norm_num at a
    exact a
  have u : VExact p.val (8*(Y+1)) 0 := by simpa using h8.mul hu.1
  have v : VExact p.val (8*(Y-1)) 0 := by simpa using h8.mul hu.2
  obtain ⟨h0,h1,h⟩ := exact_shift hp VExact.one hw u (by linear_combination eq)
  have d := (exact_shift hp VExact.one.neg hw v (by linear_combination eq)).2.2
  have sq : VExact p.val (w^2-9) (2*t) := by
    rw [two_mul,show w^2-9 = (w+3*1)*(w+3*(-1)) by ring]
    exact h.mul d
  have a : JBound (-(8*Y)) 0 0 := by
    simpa using ((JBound.natCast (p:=p.val) 8).mul hy).neg
  have jet := derivative hp h0 h1 hw a (by linear_combination eq) sq
  refine Local.inactive (m:=t) (D:=t) (by simpa using jet) h0 ?_
  simp only [hp,vd,wild,n,ite_true,abs_of_nonneg h0,Nat.cast_ofNat]
  exact le_min (by linarith) (by linarith)

end
end OcticThree
#print axioms OcticThree.marked_gain
#print axioms OcticThree.unmarked_gain

