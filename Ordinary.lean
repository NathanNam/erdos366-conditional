import OAI.NumberTheory.Beal.Cyclic.FiberNumbers

/- Ordinary primes on the harmonic quartic. -/
namespace Ordinary366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false

variable {p : Nat.Primes} {w C s : PadicAlgCl p.val} {e a b k : ℝ}

private lemma two (hp : 3 < p.val) :
    VExact p.val (2 : PadicAlgCl p.val) 0 := by
  simpa only [ite_eq_right (by omega : p.val ≠ 2)] using (VExact.two (p:=p.val))

private lemma threeV (hp : 3 < p.val) :
    VExact p.val (3 : PadicAlgCl p.val) 0 := by
  simpa only [ite_eq_right (by omega : p.val ≠ 3), Nat.cast_ofNat] using
    (VExact.prime (p:=p.val) Nat.prime_three)

private lemma four (hp : 3 < p.val) (hs : JExact s 0 0) :
    VExact p.val (4*s) 0 := by
  have h := ((two hp).mul (two hp)).mul hs.val
  norm_num at h
  exact h

theorem unit (hp : 3 < p.val) (he : 0 ≤ e) (hs : JExact s 0 0)
    (hc : VExact p.val C e)
    (eq : (w-s)*(w+3*s)^3 = C*w^3) : VExact p.val w 0 := by
  have t : VExact p.val (3*s) 0 := by simpa using (threeV hp).mul hs.val
  have wn : w ≠ 0 := by
    intro h
    rw [h,zero_sub,zero_add,zero_pow (by decide),mul_zero] at eq
    exact (mul_ne_zero (neg_ne_zero.mpr hs.val.ne) (pow_ne_zero _ t.ne)) eq
  obtain ⟨m,hm⟩ := VExact.exists (p:=p.val) wn
  by_cases hz : m = 0
  · rwa [hz] at hm
  have h := (hm.sub_of_ne hs.val hz).mul ((hm.add_of_ne t hz).pow 3)
  rw [eq] at h
  have z := h.unique (hc.mul (hm.pow 3))
  push_cast at z
  rcases min_choice m 0 with h|h <;> rw [h] at z
  · have := min_le_right m (0:ℝ)
    rw [h] at this
    exact (hz (by linarith)).elim
  · have := min_le_left m (0:ℝ)
    rw [h] at this
    exact (hz (by linarith)).elim

private lemma depths (hp : 3 < p.val) (he : 0 ≤ e) (hs : JExact s 0 0)
    (hc : VExact p.val C e)
    (eq : (w-s)*(w+3*s)^3 = C*w^3) :
    ∃ a b, VExact p.val (w-s) a ∧ VExact p.val (w+3*s) b ∧
      a+3*b=e ∧ (a=0 ∨ b=0) := by
  have hw := unit hp he hs hc eq
  have nn := mul_ne_zero hc.ne (pow_ne_zero 3 hw.ne)
  rw [← eq] at nn
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul nn)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (show w+3*s ≠ 0 from fun hz => nn (by rw [hz,zero_pow (by decide),mul_zero]))
  have h := ha.mul (hb.pow 3)
  rw [eq] at h
  have c := h.unique (hc.mul (hw.pow 3))
  norm_num at c
  refine ⟨a,b,ha,hb,c,?_⟩
  have ha0 : 0 ≤ a := ha.bound_iff.mp (hw.bound.sub hs.val.bound)
  have h3 : VExact p.val (3*s) 0 := by simpa using (threeV hp).mul hs.val
  have hb0 : 0 ≤ b := hb.bound_iff.mp (hw.bound.add h3.bound)
  have dd := hb.bound.sub_min ha.bound
  rw [show w+3*s-(w-s)=4*s by ring] at dd
  have lo := (four hp hs).bound_iff.mp dd
  rcases min_choice b a with h|h <;> rw [h] at lo
  · right;linarith
  · left;linarith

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

private lemma common (hk : 0 ≤ k)
    (hx : VExact p.val (w-s) a) (hy : VExact p.val (w+3*s) b)
    (hw : VExact p.val w 0) (hc : JExact C e (e-k))
    (eq : (w-s)*(w+3*s)^3=C*w^3) (depth : a+3*b=e)
    (h1 : VExact p.val (w-3*s) 0)
    (j : Jet p.val) (d : ℂ_[p.val])
    (dx : VBound p.val (j.D (w-s)-d) (a-k))
    (dy : VBound p.val (j.D (w+3*s)-d) (b-k))
    (dw : VBound p.val (j.D w-d) 0) :
    VBound p.val d (a+b-k) := by
  have h := hw.coe.bound.mul (replace hk j hx hy hw hc eq depth d dx dy dw)
  apply ((hy.coe.pow 2).mul (h1.coe.pow 2)).cancel_left
  norm_num only [Nat.cast_ofNat]
  rw [show 2*b+0+(a+b-k)=0+(e-k) by linarith]
  apply h.congr
  have he := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] at he ⊢
  linear_combination -3*d*he


private lemma jet (hp : 3 < p.val) (hk : 0 ≤ k) (he : 3*k ≤ e)
    (hs : JExact s 0 0)
    (hx : VExact p.val (w-s) a) (hy : VExact p.val (w+3*s) b)
    (hw : VExact p.val w 0) (hc : JExact C e (e-k))
    (eq : (w-s)*(w+3*s)^3=C*w^3) (dep : a+3*b=e)
    (alt : a=0 ∨ b=0) (h1 : VExact p.val (w-3*s) 0) :
    JExact w 0 0 ∧ (a≠0 → JBound (w-s) e (e-k)) := by
  have key := common hk hx hy hw hc eq dep h1
  have t : JExact (3:PadicAlgCl p.val) 0 0 := by
    have t3B : JBound (3:PadicAlgCl p.val) 0 0 := by
      simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 3
    exact t3B.exact (threeV hp)
  have t3 : JExact (3*s) 0 0 := by simpa using t.mul hs
  have diffX (j : Jet p.val) : VBound p.val (j.D w-j.D (w-s)) 0 := by
    have h := j.add_err (hw.bound.sub hs.val.bound) hs.val.bound
    rw [sub_add_cancel] at h
    simpa using h.add (hs.der j)
  have diffY (j : Jet p.val) : VBound p.val (j.D w-j.D (w+3*s)) 0 := by
    have h := j.add_err hw.bound t3.val.bound
    simpa using (h.add (t3.der j)).neg
  rcases alt with h|h
  · refine ⟨⟨hw,?_⟩,fun ha => (ha h).elim⟩
    intro j
    have dxy := (diffY j).sub (diffX j)
    rw [sub_sub_sub_cancel_left] at dxy
    have out := key j (j.D (w+3*s)) (dxy.mono (by linarith))
      (by rw [sub_self]; exact VBound.zero) (diffY j)
    simpa using (diffY j).add (out.mono (by linarith : 0 ≤ a+b-k))
  · have ae : a=e := by linarith
    have out (j : Jet p.val) : VBound p.val (j.D (w-s)) (e-k) := by
      have dyx := (diffX j).sub (diffY j)
      rw [sub_sub_sub_cancel_left] at dyx
      apply (key j (j.D (w-s)) (by rw [sub_self]; exact VBound.zero)
        (dyx.mono (by linarith)) (diffX j)).mono
      linarith
    refine ⟨⟨hw,?_⟩,fun _ => ⟨hx.bound.mono ae.ge,out⟩⟩
    intro j
    simpa using (diffX j).add ((out j).mono (by linarith : 0 ≤ e-k))

theorem marked (hp : 3 < p.val) (he : 3 ≤ e) (hs : JExact s 0 0)
    (hc : JExact C e (e-1))
    (eq : (w-s)*(w+3*s)^3=C*w^3)
    (hx : VExact p.val (w-s) a) :
    JExact w 0 0 ∧ (a≠0 → JBound (w-s) e (e-1)) := by
  obtain ⟨a',b,ha,hy,dep,alt⟩ := depths hp (by linarith) hs hc.val eq
  obtain rfl := ha.unique hx
  have hw := unit hp (by linarith) hs hc.val eq
  apply jet hp (by norm_num) (by linarith) hs ha hy hw hc eq dep alt
  have h2 : VExact p.val (2*s) 0 := by simpa using (two hp).mul hs.val
  rcases alt with h|h
  · have h6 := (threeV hp).mul h2
    have z := h6.neg.add_of_lt hy.bound (by linarith)
    rw [show -(3*(2*s))+(w+3*s)=w-3*s by ring,zero_add] at z
    exact z
  · have z := h2.neg.add_of_lt ha.bound (by linarith)
    rwa [show -(2*s)+(w-s)=w-3*s by ring] at z

private lemma inactive {q : ℝ} (hp : 3 < p.val)
    (hw : JExact w 0 0) : hex.Local p q w 0 := by
  refine Local.inactive (m:=0) (D:=0) (by simpa using hw) le_rfl ?_
  norm_num [vd,wild,n,show p.val ≠ 3 by omega]

theorem unmarkedJet {C' : PadicAlgCl p.val} (hp : 3 < p.val)
    (hc : JExact C 0 0) (hc' : VExact p.val C' 0)
    (eq : (w-1)*(w+3)^3=C*w^3) (eq' : (w+1)*(w-3)^3=C'*w^3) :
    JExact w 0 0 := by
  have h : (w-1)*(w+3*1)^3=C*w^3 := by simpa using eq
  have h' : (w-(-1))*(w+3*(-1))^3=C'*w^3 := by simpa [sub_eq_add_neg] using eq'
  have hs : JExact (1 : PadicAlgCl p.val) 0 0 := JExact.one
  obtain ⟨a,b,hx,hy,dep,alt⟩ := depths hp le_rfl hs hc.val h
  obtain ⟨a',b',_,hy',dep',alt'⟩ := depths hp le_rfl hs.neg hc' h'
  have hb : b'=0 := by rcases alt' with h|h <;> linarith
  have h1 : VExact p.val (w-3*1) 0 := by simpa [sub_eq_add_neg,hb] using hy'
  have hw := unit hp le_rfl hs hc.val h
  exact (jet hp (k:=0) le_rfl (by norm_num) hs hx hy hw
    (by simpa using hc) h dep alt h1).1

theorem unmarked {q : ℝ} {C' : PadicAlgCl p.val} (hp : 3 < p.val)
    (hc : JExact C 0 0) (hc' : VExact p.val C' 0)
    (eq : (w-1)*(w+3)^3=C*w^3) (eq' : (w+1)*(w-3)^3=C'*w^3) :
    hex.Local p q w 0 :=
  inactive hp (unmarkedJet hp hc hc' eq eq')

private lemma sign (f : Bool) :
    JExact (ε f : PadicAlgCl p.val) 0 0 := by
  cases f
  · exact JExact.one.neg
  · exact JExact.one

private lemma packet (hp : 3 < p.val) (f : Bool) (he : 3 ≤ e)
    (hc : JExact C e (e-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i - ε f)*(roots i+3*ε f)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i - ε f)) e) :
    (∀ i, JExact (roots i) 0 0) ∧ ∃ i, JBound (roots i - ε f) e (e-1) := by
  have nz (i : Fin 4) : roots i - ε f ≠ 0 := by
    intro hz
    exact prod.ne (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  choose A hA using fun i => VExact.exists (p:=p.val) (nz i)
  have all (S : Finset (Fin 4)) :
      VExact p.val (∏ i ∈ S, (roots i - ε f)) (∑ i ∈ S, A i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (VExact.one (p:=p.val) (K:=PadicAlgCl p.val))
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (hA i).mul ih
  have tot : (∑ i, A i) = e := (all _).unique prod
  have key := fun i => marked hp he (sign f) hc (eq i) (hA i)
  refine ⟨fun i => (key i).1,?_⟩
  have some : ∃ i, A i ≠ 0 := by
    by_contra! allzero
    simp only [allzero, Finset.sum_const_zero] at tot
    linarith
  obtain ⟨i,hi⟩ := some
  exact ⟨i,(key i).2 hi⟩

private lemma test (hp : 3 < p.val) (f : Bool) {q m c d t : ℝ}
    (hj : JBound (w - ε f) m (m-1)) (hm : 1 < m)
    (hc : c ≤ m) (hd : d ≤ m-1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (ge : t ≤ score q (hex.weightLog f) c d) :
    hex.Local p q w t := by
  have zero : hex.vf p.val f = 0 := by cases f <;> norm_num [vf,vd,wild,n,show p.val ≠ 3 by omega]
  have z : hex.depth p.val f m = m := by rw [depth,zero]; norm_num [vd,wild,n,show p.val ≠ 3 by omega]
  refine Local.active f c d hj ?_ (by rwa [z]) (by rwa [z]) hd0 hdc ?_
  · norm_num [wild,vd,n,show p.val ≠ 3 by omega];linarith
  · simpa only [zero,mul_zero,zero_add] using ge

/-- A marked prime gives the whole ordinary benchmark on a single branch. -/
theorem benchmark (hp : 3 < p.val) (f : Bool) (he : 3 ≤ e)
    (hc : JExact C e (e-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i - ε f)*(roots i+3*ε f)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i - ε f)) e)
    {q c d B : ℝ} (cmax : c ≤ e) (dmax : d ≤ e-1)
    (hd : 0 ≤ d) (dc : d ≤ c) (gain : B ≤ score q (hex.weightLog f) c d) :
    ∃ g : Fin 4 → ℝ, (∀ i, hex.Local p q (roots i) (g i)) ∧ ∑ i, g i = B := by
  obtain ⟨units,i,hi⟩ := packet hp f he hc roots eq prod
  refine ⟨fun j => if j=i then B else 0,?_,by simp⟩
  intro j
  dsimp only
  by_cases h : j=i
  · subst j
    rw [ite_eq_left rfl]
    exact test hp f hi (by linarith) cmax dmax hd dc gain
  · rw [ite_eq_right h]
    exact inactive hp (units j)

#print axioms Ordinary366.marked
#print axioms Ordinary366.unmarkedJet
#print axioms Ordinary366.unmarked
#print axioms Ordinary366.benchmark

end
end Ordinary366
