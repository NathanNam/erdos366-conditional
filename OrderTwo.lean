import CubeLocal

/- An order-2 short coefficient for the same quartic at p ≠ 3.
   One proxy for all derivatives suffices on every branch. -/
namespace CubePair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ShortTwo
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




private lemma active_test (hp : 3 < p.val)
    (hj : JBound (w - 1) 2 (2-1)) :
    hex.Local p q w 0.897 := by
  have ge : (0.897:ℝ) ≤ score q (hex.weightLog true) 2 1 := by
    simp [score,weightLog,q]
    beal_num
  have zero : hex.vf p.val true = 0 := by norm_num [vf,vd,wild,n,show p.val ≠ 3 by omega]
  have z : hex.depth p.val true 2 = 2 := by
    rw [depth,zero]
    norm_num [vd,wild,n,show p.val ≠ 3 by omega]
  refine Local.active (m:=2) true 2 1 hj ?_ (by rw [z]) (by rw [z];norm_num)
    (by norm_num) (by norm_num) ?_
  · norm_num [wild,vd,n,show p.val ≠ 3 by omega]
  · simpa only [zero,mul_zero,zero_add] using ge

private lemma proxy_bound {m : ℝ}
    (hw : VExact p.val w 0)
    (hx : VExact p.val (w-1) a) (hy : VExact p.val (w+3*1) b)
    (h1 : VExact p.val (w-3*1) m) (h4 : JBound (4:PadicAlgCl p.val) (b-1) (b-1))
    (hc : JExact C e (e-1)) (eq : (w-1)*(w+3*1)^3=C*w^3)
    (dep : a+3*b=e) (ha : b-1 ≤ a) (hb : 0 ≤ a) :
    JBound (w-1) a (a+b-1-2*m) := by
  refine ⟨hx.bound,?_⟩
  intro j
  have dy := j.add_err (hx.bound.mono ha) h4.val
  rw [show w-1+4 = w+3*1 by ring] at dy
  have dw := j.add_err (hx.bound.mono hb) (JExact.one (p:=p.val)).val.bound
  rw [sub_add_cancel] at dw
  exact common (by norm_num) hx hy hw hc eq dep h1 j (j.D (w-1))
    (by rw [sub_self]; exact VBound.zero) (by simpa using dy.add (h4.der j))
    (by simpa using dw.add ((JExact.one (p:=p.val)).der j))

private lemma inactive_test {m : ℝ} (hp : p.val ≠ 3) (hm : m ≤ 0) (ha : 0 ≤ a)
    (hw : VExact p.val w 0)
    (hx : JBound (w-1) a m) :
    hex.Local p q w m := by
  have j := (hx.mono ha le_rfl).add ((JExact.one (p:=p.val)).bound.mono le_rfl hm)
  rw [sub_add_cancel] at j
  refine Local.inactive (m:=0) (D:=-m) (by simpa using j.exact hw) (by linarith) ?_
  norm_num [vd,wild,n,hp]
  exact hm


private lemma vals (hw : VExact p.val w 0) (hp : p.val ≠ 3)
    (hc : JExact C e (e-1)) (eq : (w-1)*(w+3*1)^3=C*w^3) :
    ∃ a b, VExact p.val (w-1) a ∧ VExact p.val (w+3*1) b ∧
    a+3*b=e ∧ 0 ≤ a ∧ 0 ≤ b := by
  have h3 : VExact p.val (3*1:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right hp, Nat.cast_ofNat,mul_one] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have nn := mul_ne_zero hc.val.ne (pow_ne_zero 3 hw.ne)
  rw [← eq] at nn
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul nn)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (show w+3*1 ≠ 0 from fun hz => nn
    (by rw [hz,zero_pow (by decide),mul_zero]))
  have h := ha.mul (hb.pow 3)
  rw [eq] at h
  have c := h.unique (hc.val.mul (hw.pow 3))
  norm_num at c
  refine ⟨a,b,ha,hb,c,ha.bound_iff.mp (hw.bound.sub VExact.one.bound),
    hb.bound_iff.mp (hw.bound.add h3.bound)⟩

private lemma binary (hw : VExact p.val w 0) (hp : p.val=2)
    (hc : JExact C 6 (6-1)) (eq : (w-1)*(w+3*1)^3=C*w^3) :
    hex.Local p q w 0 := by
  obtain ⟨a,b,hx,hy,dep,ha,hb⟩ := vals hw (by omega) hc eq
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))
  have h4 : JExact (4:PadicAlgCl p.val) 2 1 := by
    have v := JExact.two_of h2
    have vv := v.mul_loss v
    norm_num at vv
    exact vv
  have ab : a=b := by
    by_contra h
    have d := hy.sub_of_ne hx (Ne.symm h)
    rw [show w+3*1-(w-1)=4 by ring] at d
    have v := d.unique h4.val
    have f := min_le_left b a
    have t := min_le_right b a
    linarith
  have h1 : VExact p.val (w-3*1) 1 := by
    have h := h2.neg.add_of_lt hx.bound (by linarith)
    rwa [show -(2:PadicAlgCl p.val)+(w-1)=w-3*1 by ring] at h
  have j := proxy_bound hw hx hy h1 (h4.bound.mono (by linarith) (by linarith))
    hc eq dep (by linarith) ha
  exact inactive_test (by omega) le_rfl ha hw (j.mono le_rfl (by linarith))


private lemma odd (hw : VExact p.val w 0) (hp : 3 < p.val)
    (hc : JExact C 2 (2-1)) (eq : (w-1)*(w+3*1)^3=C*w^3) :
    hex.Local p q w (-1/3) ∧
    (padVal (w-1) ≠ 0 → hex.Local p q w 0.897) := by
  obtain ⟨a,b,hx,hy,dep,ha,hb⟩ := vals hw (by omega) hc eq
  have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (by omega : p.val ≠ 2)] using (VExact.two (p:=p.val))
  have h3 : VExact p.val (3:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (by omega : p.val ≠ 3),Nat.cast_ofNat] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have h4 : VExact p.val (4:PadicAlgCl p.val) 0 := by
    have v := h2.mul h2
    norm_num at v
    exact v
  have z := hy.bound.sub_min hx.bound
  rw [show w+3*1-(w-1)=4 by ring] at z
  have lo := h4.bound_iff.mp z
  have alt : a=0 ∨ b=0 := by
    rcases min_choice b a with h|h <;> rw [h] at lo
    · right;linarith
    · left;linarith
  have h1 : VExact p.val (w-3*1) 0 := by
    rcases alt with h|h
    · have t := (h2.mul h3).neg.add_of_lt hy.bound (by linarith)
      rwa [show -(2*3)+(w+3*1)=w-3*1 by ring,zero_add] at t
    · have t := h2.neg.add_of_lt hx.bound (by linarith)
      rwa [show -(2:PadicAlgCl p.val)+(w-1)=w-3*1 by ring] at t
  have v : JBound (4:PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 4
  have j := proxy_bound hw hx hy h1 (v.mono (by linarith) (by linarith))
    hc eq dep (by linarith) ha
  refine ⟨inactive_test (by omega) (by norm_num) ha hw (j.mono le_rfl (by linarith)),?_⟩
  rw [hx.padVal]
  intro hn
  have h := alt.resolve_left hn
  exact active_test hp (j.mono (by linarith) (by linarith))


end ShortTwo

/-- The cost of a prime of exact order two on the short side, before division by four. -/
theorem two_order {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (h0 : z ≠ 0) (_h1 : z-1 ≠ 0) (p : Nat.Primes) (hp : p.val ≠ 3)
    (σ : Qbar →+* PadicAlgCl p.val) (e : z.natAbs.factorization p.val=2) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (σ (w i)) (d i)) ∧ -0.103 ≤ ∑ i, d i := by
  by_cases p2 : p.val=2
  · obtain ⟨C,hc,eq,_⟩ := h.flag_two σ p2 true h0
    simp only [zflag,ite_true,e,Nat.cast_ofNat,show (2:ℝ)+4=6 by norm_num] at hc
    exact ⟨fun _ => 0,fun i => ShortTwo.binary (h.unit σ hp i) p2 hc (eq i),by norm_num⟩
  obtain ⟨C,hc,_,eq,prod⟩ := h.flag_odd σ p2 true h0
  simp only [zflag,ite_true,e,Nat.cast_ofNat] at hc prod
  have low := p.property.two_le
  have data (i : Fin 4) := ShortTwo.odd (h.unit σ hp i) (by omega) hc (eq i)
  have tot := sum4 prod
  have ex : ∃ i, padVal (σ (w i)-1) ≠ 0 := by
    by_contra! no
    norm_num [ε,no] at tot
  obtain ⟨i,hi⟩ := ex
  refine ⟨fun j => (if j=i then 0.897+1/3 else 0) - 1/3,?_,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [ite_true,add_sub_cancel_right] using (data i).2 hi
    · simpa only [ite_eq_right hj,zero_sub,neg_div] using (data j).1
  · rw [Finset.sum_sub_distrib]
    norm_num

end
end CubePair

#print axioms CubePair.two_order
