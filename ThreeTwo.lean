import ThreeMarked

/- At order two the short branch permits a light estimate. Each of the three
   nonunit derivatives can lose an additional one third of a valuation unit.
   This module follows the proxy proof in ThreeMarked for the lower order. -/

namespace Three366.Two
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {p : Nat.Primes} {z : ℤ} {w C s : PadicAlgCl p.val}
  {m a b t r : ℝ}

private lemma depths (hp : p.val = 3) (hs : JExact s 0 0)
    (hm : 2 ≤ m) (hc : VExact p.val C m) (hw : VExact p.val w t)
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
    (hm : 2 ≤ m) (hc : JExact C m (m-1)) (hw : VExact p.val w 0)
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
    (hm : 2 ≤ m) (hc : JExact C m (m-1)) (hw : VExact p.val w 1)
    (eq : (w-s)*(w+3*s)^3=C*w^3)
    (hx : VExact p.val (w-s) 0) (hy : VExact p.val (w+3*s) (1+m/3)) :
    JExact w 1 (-1/3) := by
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
    (r:=1+0+2*(1+m/3)+(-1/3)) (x.mono (by linarith)) dy
    (by rw [sub_self]; exact VBound.zero) (by linarith) (by linarith) (by linarith)
  apply u.coe.cancel_left
  simpa only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] using h

end
end Three366.Two

namespace Three366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape QuarticGlobal
noncomputable section
set_option autoImplicit false

/-- At valuation two on the short side, the four gains sum to exactly −4. -/
theorem order_two {z : ℤ} {w : Fin 4 → Qbar} {p : Nat.Primes}
    (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val) (hp : p.val=3)
    (e : z.natAbs.factorization p.val=2) (h0 : z ≠ 0) (q : ℝ) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (σ (w i)) (d i)) ∧ ∑ i, d i = -4 := by
  obtain ⟨C,hc,_,eq,v⟩ := h.flag_odd σ (by omega) true h0
  simp only [zflag,ite_true,e,Nat.cast_ofNat] at hc v
  have hs := eps_jet p true
  have nw (i) := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))
  have val (i) := Two.depths hp hs le_rfl hc.val (nw i) (eq i)
  obtain ⟨i,ux,rest⟩ := unique_branch (lo:=0) (hi:=2)
    (fun i => padVal (σ (w i) - ε true)) (by norm_num)
    (by simpa using sum4 v) (fun i => by
      rcases val i with hh|hh
      · exact Or.inr hh.2.1.padVal
      · exact Or.inl hh.2.1.padVal)
  refine ⟨fun j => (if j=i then 2 else 0) - 3/2, ?_, ?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      rcases val i with ⟨t,x,y⟩|⟨_,x,_⟩
      · have a := nw i
        rw [t] at a
        have jet := Two.unit_jet hp hs le_rfl hc a (eq i) x y
        refine Local.light true jet ?_ ?_ <;> norm_num [hp,depth,vd,vf,wild,n]
      · linarith [x.padVal]
    · rcases val j with ⟨_,x,_⟩|⟨t,x,y⟩
      · linarith [rest j hj,x.padVal]
      · have a := nw j
        rw [t] at a
        have jet := Two.other_jet hp hs le_rfl hc a (eq j) x y
        refine Local.inactive (m:=1) (D:=4/3) ?_ (by norm_num) ?_
        · rw [show (1:ℝ)-4/3 = -1/3 by norm_num]
          exact jet
        · norm_num [hp,hj,vd,wild,n]
  · rw [Finset.sum_sub_distrib,Fintype.sum_ite_eq' i (fun _ => (2:ℝ))]
    norm_num [Finset.sum_const]

theorem at_three_two {z : ℤ} {w : Fin 4 → Qbar} {p : Nat.Primes}
    (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val) (hp : p.val=3)
    (e : z.natAbs.factorization p.val=2) (h0 : z ≠ 0) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p (153/40) (σ (w i)) (d i)) ∧ -4.11 ≤ ∑ i, d i := by
  obtain ⟨d,a,b⟩ := order_two h σ hp e h0 (153/40)
  exact ⟨d,a,by rw [b]; norm_num⟩

end
end Three366
#print axioms Three366.order_two
#print axioms Three366.at_three_two

