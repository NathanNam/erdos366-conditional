import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import OAI.NumberTheory.Beal.Numerics

/- The joint 2-adic estimate for the harmonic quartic.
   The sum runs over the four branches before averaging. -/
namespace HarmonicTwo
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false

variable {p : Nat.Primes} {w C s : PadicAlgCl p.val} {e a b : ℝ}

private lemma two (hp : p.val = 2) :
    VExact p.val (2 : PadicAlgCl p.val) 1 := by
  simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))

private lemma four (hp : p.val = 2) (hs : JExact s 0 0) :
    JExact (4*s) 2 1 := by
  have t := JExact.two_of (two hp)
  have h := (t.mul_loss t).mul_loss (hs.mono (by norm_num : (0:ℝ) - 1 ≤ 0))
  norm_num at h
  exact h

private lemma threeV (hp : p.val = 2) :
    VExact p.val (3 : PadicAlgCl p.val) 0 := by
  have h := (VExact.one (p:=p.val) (K:=PadicAlgCl p.val)).add_of_lt
    (two hp).bound (by norm_num)
  norm_num at h
  exact h

theorem unit (hp : p.val = 2) (he : 3 ≤ e) (hs : JExact s 0 0)
    (hc : VExact p.val C (e+4))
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
    linarith
  · have := min_le_left m (0:ℝ)
    rw [h] at this
    linarith

private lemma depths (hp : p.val = 2) (he : 3 ≤ e) (hs : JExact s 0 0)
    (hc : VExact p.val C (e+4))
    (eq : (w-s)*(w+3*s)^3 = C*w^3) :
    ∃ a b, VExact p.val (w-s) a ∧ VExact p.val (w+3*s) b ∧
      a+3*b=e+4 ∧ ((a=b ∧ a=(e+4)/4) ∨ min a b=2) := by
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
  by_cases ab : a=b
  · exact Or.inl ⟨ab,by linarith⟩
  · have k := ha.sub_of_ne hb ab
    rw [show w-s-(w+3*s)= -(4*s) by ring] at k
    exact Or.inr (k.unique (four hp hs).val.neg)

/-- Relating the two derivatives uses the fact that v(D(4s)) ≥ 1. -/
private lemma difference (hp : p.val = 2) (hs : JExact s 0 0)
    (ha : VExact p.val (w-s) a) (ha1 : 1 < a) (j : Jet p.val) :
    VBound p.val (j.D (w+3*s)-j.D (w-s)) 1 ∧
    VBound p.val (j.D w-j.D (w-s)) 0 := by
  have z := four hp hs
  have eq := j.add_err (ha.bound.mono ha1.le) (z.val.bound.mono (by norm_num : (1:ℝ) ≤ 2))
  rw [show w-s+4*s = w+3*s by ring] at eq
  have eq' := j.add_err (ha.bound.mono (by linarith : (0:ℝ) ≤ a)) hs.val.bound
  rw [sub_add_cancel] at eq'
  exact ⟨by simpa using eq.add (z.der j),by simpa using eq'.add (hs.der j)⟩

private lemma proxy_eq (j : Jet p.val) {x y : PadicAlgCl p.val}
    (hx : VExact p.val x a) (hy : VExact p.val y b)
    (hw : VExact p.val w 0) (hc : JExact C (e+4) (e+4-1))
    (eq : x*y^3=C*w^3) (depth : a+3*b=e+4) :
    VBound p.val ((y : ℂ_[p.val])^3*j.D x+
      3*x*(y : ℂ_[p.val])^2*j.D y - 3*C*(w : ℂ_[p.val])^2*j.D w) (e+4-1) := by
  have left := (j.proxy hx.bound).mul ((j.proxy hy.bound).pow 3)
  have right := (j.proxy hc.val.bound).mul ((j.proxy hw.bound).pow 3)
  rw [eq] at left
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, mul_zero, add_zero] at left right
  rw [depth] at left
  have t := (hw.coe.pow 3).bound.mul (hc.der j)
  rw [mul_zero,zero_add] at t
  apply (((right.err.sub left.err).mono (by linarith : e+4-1 ≤ e+4)).add t).congr
  simp only [PadicComplex.coe_eq,map_pow]
  ring

private lemma replace (j : Jet p.val) {x y : PadicAlgCl p.val}
    (hx : VExact p.val x a) (hy : VExact p.val y b)
    (hw : VExact p.val w 0) (hc : JExact C (e+4) (e+4-1))
    (eq : x*y^3=C*w^3) (depth : a+3*b=e+4) (d : ℂ_[p.val])
    (dx : VBound p.val (j.D x-d) (a-1))
    (dy : VBound p.val (j.D y-d) (b-1))
    (dw : VBound p.val (j.D w-d) 0) :
    VBound p.val
      (((y : ℂ_[p.val])^3 + 3*x*(y : ℂ_[p.val])^2 - 3*C*(w : ℂ_[p.val])^2)*d)
      (e+4-1) := by
  have main := proxy_eq j hx hy hw hc eq depth
  have c3 : VBound p.val (3:ℂ_[p.val]) 0 := by
    simpa only [Nat.cast_ofNat] using VBound.natCast (K:=ℂ_[p.val]) (p:=p.val) 3
  have A := ((hy.coe.pow 3).bound.mul dx)
  have B := (((c3.mul hx.coe.bound).mul (hy.coe.pow 2).bound).mul dy)
  have D := (((c3.mul hc.val.coe.bound).mul (hw.coe.pow 2).bound).mul dw)
  push_cast at A B D
  apply (((main.sub (A.mono (by linarith))).sub (B.mono (by linarith))).add
    (D.mono (by linarith))).congr
  ring

private lemma common (hp : p.val = 2) (hs : JExact s 0 0)
    (hx : VExact p.val (w-s) a) (hy : VExact p.val (w+3*s) b)
    (hw : VExact p.val w 0) (hc : JExact C (e+4) (e+4-1))
    (eq : (w-s)*(w+3*s)^3=C*w^3) (depth : a+3*b=e+4)
    (large : 1 < a)
    (j : Jet p.val) (d : ℂ_[p.val])
    (dx : VBound p.val (j.D (w-s)-d) (a-1))
    (dy : VBound p.val (j.D (w+3*s)-d) (b-1))
    (dw : VBound p.val (j.D w-d) 0) :
    VBound p.val d (a+b-3) := by
  have h := hw.coe.bound.mul (replace j hx hy hw hc eq depth d dx dy dw)
  have h2 : VExact p.val (2*s) 1 := by simpa using (two hp).mul hs.val
  have h1 : VExact p.val (w-3*s) 1 := by
    have zz := h2.neg.add_of_lt hx.bound large
    rwa [show -(2*s)+(w-s)=w-3*s by ring] at zz
  apply ((hy.coe.pow 2).mul (h1.coe.pow 2)).cancel_left
  norm_num only [Nat.cast_ofNat]
  rw [show 2*b+2+(a+b-3)=0+(e+4-1) by linarith]
  apply h.congr
  have he := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] at he ⊢
  linear_combination -3*d*he

theorem jet (hp : p.val = 2) (he : 3 ≤ e) (hs : JExact s 0 0)
    (hc : JExact C (e+4) (e+4-1))
    (eq : (w-s)*(w+3*s)^3=C*w^3)
    (hx : VExact p.val (w-s) a) :
    (e=3 → JBound (w-s) (3/2) (3/2-1)) ∧
    (4≤e → (a=2 ∨ a=e-2) ∧ JBound (w-s) a (a-1)) := by
  obtain ⟨a',b,ha,hy,dep,alt⟩ := depths hp he hs hc.val eq
  obtain rfl := ha.unique hx
  have hw := unit hp he hs hc.val eq
  have key := common hp hs ha hy hw hc eq dep
  have small := difference hp hs ha
  constructor
  · intro case3
    have high : a' = 7/4 ∧ b = 7/4 := by
      rcases alt with hh|hh
      · constructor <;> linarith [hh.1,hh.2]
      · have x := min_le_left a' b
        have y := min_le_right a' b
        linarith
    refine ⟨ha.bound.mono (by linarith [high.1]),?_⟩
    intro j
    obtain ⟨h1,h2⟩ := small (by linarith [high.1]) j
    apply (key (by linarith [high.1]) j (j.D (w-s)) (by rw [sub_self];exact VBound.zero)
      (h1.mono (by linarith [high.2])) h2).mono
    linarith [high.1,high.2]
  · intro case4
    have high : 2≤a' ∧ 2≤b ∧ (a'=2 ∨ b=2) := by
      rcases alt with hh|hh
      · have h4 := (four hp hs).val
        have hle : min a' b ≤ 2 := by
          have dd := hy.bound.sub_min ha.bound
          rw [show w+3*s-(w-s)=4*s by ring, min_comm] at dd
          exact h4.bound_iff.mp dd
        rw [hh.1,min_self] at hle
        exact ⟨by linarith [hh.1,hh.2],by linarith [hh.1,hh.2],Or.inl (by linarith [hh.1,hh.2])⟩
      · have x := min_le_left a' b
        have y := min_le_right a' b
        rcases min_choice a' b with m|m
        · exact ⟨by linarith,by linarith,Or.inl (by linarith)⟩
        · exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩
    refine ⟨high.2.2.imp id (by intro z;linarith),ha.bound,?_⟩
    intro j
    obtain ⟨h1,h2⟩ := small (by linarith [high.1]) j
    rcases high.2.2 with z|z
    · have diff := h1.neg
      rw [neg_sub] at diff
      have hw' := h2.add (diff.mono (by norm_num : (0:ℝ) ≤ 1))
      rw [sub_add_sub_cancel] at hw'
      have out := key (by linarith) j (j.D (w+3*s)) (diff.mono (by linarith))
        (by rw [sub_self]; exact VBound.zero) hw'
      simpa using (diff.mono (by linarith : a'-1 ≤ 1)).add
        (out.mono (by linarith [high.2.1] : a'-1 ≤ a'+b-3))
    · apply (key (by linarith [high.1]) j (j.D (w-s))
        (by rw [sub_self];exact VBound.zero) (h1.mono (by linarith)) h2).mono
      linarith

#print axioms HarmonicTwo.jet

theorem coefficient {Z : PadicAlgCl p.val} (hp : p.val = 2) (hz : JExact Z e (e-1)) :
    JExact (16*Z) (e+4) (e+4-1) := by
  have ht : JExact (16:PadicAlgCl p.val) 4 (4-1) := by
    have h := (JExact.two_of (two hp)).pow_loss 4
    norm_num at h ⊢
    exact h
  rw [add_comm e 4]
  exact ht.mul_loss hz

private lemma sign (f : Bool) :
    JExact (ε f : PadicAlgCl p.val) 0 0 := by
  cases f
  · exact JExact.one.neg
  · exact JExact.one

private lemma packet (hp : p.val=2) (f : Bool) (he : 3 ≤ e)
    (hc : JExact C (e+4) (e+4-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i - ε f)*(roots i+3*ε f)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i - ε f)) (e+4)) :
    ∃ A : Fin 4 → ℝ, (∑ i, A i) = e+4 ∧
      (∀ i, VExact p.val (roots i) 0) ∧
      ∀ i, (e=3 → JBound (roots i - ε f) (3/2) (3/2-1)) ∧
        (4≤e → (A i=2 ∨ A i=e-2) ∧ JBound (roots i - ε f) (A i) (A i-1)) := by
  have nz (i : Fin 4) : roots i - ε f ≠ 0 := by
    intro hz
    exact prod.ne (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  choose A hA using fun i => VExact.exists (p:=p.val) (nz i)
  refine ⟨A,?_,fun i => unit hp he (sign f) hc.val (eq i),
    fun i => jet hp he (sign f) hc (eq i) (hA i)⟩
  apply VExact.unique _ prod
  have all (S : Finset (Fin 4)) :
      VExact p.val (∏ i ∈ S, (roots i - ε f)) (∑ i ∈ S, A i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (VExact.one (p:=p.val) (K:=PadicAlgCl p.val))
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (hA i).mul ih
  exact all _

private lemma test (hp : p.val=2) (f : Bool) {q m c d t : ℝ}
    (hj : JBound (w - ε f) m (m-1)) (hm : 1 < m)
    (hc : c ≤ m) (hd : d ≤ m-1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (ge : t ≤ score q (hex.weightLog f) c d) :
    hex.Local p q w t := by
  have zero : hex.vf p.val f = 0 := by cases f <;> norm_num [vf,vd,wild,n,hp]
  have z : hex.depth p.val f m = m := by rw [depth,zero]; norm_num [vd,wild,n,hp]
  refine Local.active f c d hj ?_ (by rwa [z]) (by rwa [z]) hd0 hdc ?_
  · norm_num [wild,vd,n,hp];linarith
  · simpa only [zero,mul_zero,zero_add] using ge

/-- An admissible ordinary benchmark at the actual order e transfers
    without loss to the four roots together, even at e=3. -/
theorem benchmark (hp : p.val=2) (f : Bool) (he : e=3 ∨ 4≤e)
    (hc : JExact C (e+4) (e+4-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i - ε f)*(roots i+3*ε f)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i - ε f)) (e+4))
    {q c d B : ℝ} (cmax : c ≤ e) (dmax : d ≤ e-1)
    (hd : 0 ≤ d) (dc : d ≤ c) (gain : B ≤ score q (hex.weightLog f) c d) :
    ∃ g : Fin 4 → ℝ, (∀ i, hex.Local p q (roots i) (g i)) ∧ ∑ i, g i = B := by
  obtain ⟨A,total,_,data⟩ := packet hp f (by rcases he with h|h <;> linarith) hc roots eq prod
  rcases he with h|h
  · refine ⟨fun _ => 1/4*B, ?_, by norm_num [Finset.sum_const]; ring⟩
    intro i
    have pos : (0:ℝ) ≤ 1/4 := by norm_num
    apply test hp f ((data i).1 h) (by norm_num) (c:=1/4*c) (d:=1/4*d)
      (by linarith) (by linarith) (by linarith) (by linarith)
    rw [score_scale _ _ _ _ pos]
    exact mul_le_mul_of_nonneg_left gain pos
  · have pe : 0 < e := by linarith
    let t (i : Fin 4) := (A i-1)*e⁻¹
    refine ⟨fun i => t i*B,?_,?_⟩
    · intro i
      obtain ⟨alt,hj⟩ := (data i).2 h
      have ha : 2 ≤ A i := by rcases alt with a|a <;> linarith
      have pos : 0 ≤ t i := mul_nonneg (by linarith) (inv_nonneg.mpr pe.le)
      have hscale : t i*e = A i-1 := inv_mul_cancel_right₀ pe.ne' _
      apply test hp f hj (by linarith) (c:=t i*c) (d:=t i*d)
        (by linarith only [hscale,mul_le_mul_of_nonneg_left cmax pos])
        (by linarith only [hscale,mul_le_mul_of_nonneg_left dmax pos,pos])
        (mul_nonneg pos hd) (mul_le_mul_of_nonneg_left dc pos)
      rw [score_scale _ _ _ _ pos]
      exact mul_le_mul_of_nonneg_left gain pos
    · dsimp only [t]
      rw [← Finset.sum_mul,← Finset.sum_mul, Finset.sum_sub_distrib,total]
      norm_num [Finset.sum_const,pe.ne']

theorem short2 : (0.9007:ℝ) ≤ score (7/2) (hex.weightLog true) 2 1 := by
  simp [score,weightLog]
  beal_num

theorem short3 : (1.6836:ℝ) ≤ score (7/2) (hex.weightLog true) 3 2 := by
  simp [score,weightLog]
  beal_num

theorem diagonal : (0.6437:ℝ) ≤ score (7/2) (hex.weightLog true) 1 1 := by
  simp [score,weightLog]
  beal_num

open Real in
theorem shortBig (ha : 3 ≤ a) :
    1.6836+0.6437*(a-3) ≤ score (7/2) (hex.weightLog true) a (a-1) := by
  have root : √((2:ℝ)*(2*3-2)) + (a-3) ≤ √((a-1)*(2*a-(a-1))) := by
    have z : √((2:ℝ)*(2*3-2)) ≤ 3 := by
      apply (sqrt_le_iff).mpr
      norm_num
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)*(2*3-2)),
      mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr ha)]
  have main := mul_le_mul_of_nonneg_left root
    (show 0 ≤ exp (-(hex.weightLog true)/2)*√(7/2) by positivity)
  have hh := mul_le_mul_of_nonneg_right diagonal (sub_nonneg.mpr ha)
  have hb := short3
  unfold score at hb hh ⊢
  norm_num only [mul_one, one_mul,show (2:ℝ)-1=1 by norm_num,sqrt_one] at hh
  linear_combination hb + hh + 4/5 * main


/-- The short branch at 2 improves the ordinary total by at least 1.19. -/
theorem short (hp : p.val=2) (he : e=4 ∨ 5≤e)
    (hc : JExact C (e+4) (e+4-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i - 1)*(roots i+3)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i - 1)) (e+4))
    {j : ℝ} (rate4 : e=4 → j ≤ 0.59795) (rate : j ≤ 0.62898) :
    ∃ g : Fin 4 → ℝ, (∀ i, hex.Local p (7/2) (roots i) (g i)) ∧
      e*j + 1.19 ≤ ∑ i, g i := by
  have lo : 4 ≤ e := by rcases he with h|h <;> linarith
  obtain ⟨A,total,_,data⟩ := packet hp true (by linarith : 3 ≤ e) hc roots
    (by simpa [ε] using eq) prod
  let g (i : Fin 4) := score (7/2) (hex.weightLog true) (A i) (A i-1)
  have split (i : Fin 4) := ((data i).2 lo).1
  have floor (i : Fin 4) : 2 ≤ A i := by rcases split i with h|h <;> linarith
  have nn (i : Fin 4) (_ : i ∈ Finset.univ) : 0 ≤ g i - 0.9007 := by
    dsimp [g]
    apply sub_nonneg.mpr
    rcases split i with b|b
    · rw [b,show (2:ℝ)-1=1 by norm_num]
      exact short2
    rcases he with h|h
    · rw [show A i=2 by linarith,show (2:ℝ)-1=1 by norm_num]
      exact short2
    exact le_trans (by linarith) (shortBig (by linarith : 3 ≤ A i))
  refine ⟨g,?_,?_⟩
  · intro i
    exact test hp true ((data i).2 lo).2 (by linarith [floor i])
      le_rfl le_rfl (by linarith [floor i]) (by linarith) le_rfl
  · rcases he with h|h
    · have low := Finset.sum_nonneg nn
      rw [Finset.sum_sub_distrib] at low
      norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] at low
      rw [h]
      linarith [rate4 h]
    · obtain ⟨i,hi⟩ : ∃ i, A i=e-2 := by
        by_contra! bad
        have two (i : Fin 4) := (split i).resolve_right (bad i)
        simp only [two,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_ofNat] at total
        linarith
      have high : 1.6836+0.6437*(A i-3) ≤ g i := shortBig (by linarith)
      have lb := Finset.single_le_sum nn (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib] at lb
      norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat] at lb
      linarith only [high,lb,h,hi,mul_le_mul_of_nonneg_left rate (by linarith : 0 ≤ e)]

theorem rates :
    4*0.59795 ≤ score (7/2) (hex.weightLog true) 4 3 ∧
    5*0.6146 ≤ score (7/2) (hex.weightLog true) 5 4 ∧
    6*0.6236 ≤ score (7/2) (hex.weightLog true) 6 5 ∧
    7*0.62898 ≤ score (7/2) (hex.weightLog true) 7 6 ∧
    3*0.23479 ≤ score (7/2) (hex.weightLog false) 2.88 2 ∧
    4*0.2622 ≤ score (7/2) (hex.weightLog false) 4 3 := by
  simp only [score,weightLog]
  exact ⟨by beal_num, by beal_num, by beal_num, by beal_num, by beal_num, by beal_num⟩

/-- The long case with exactly the rates used in the search. -/
theorem long (hp : p.val=2) (he : e=3 ∨ 4≤e)
    (hc : JExact C (e+4) (e+4-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i + 1)*(roots i-3)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i + 1)) (e+4)) :
    ∃ g : Fin 4 → ℝ, (∀ i, hex.Local p (7/2) (roots i) (g i)) ∧
      ∑ i, g i = e*(if e=3 then 0.23479 else 0.2622) := by
  have applyG {c d B : ℝ} := benchmark (q:=7/2) (c:=c) (d:=d) (B:=B) hp false he hc roots
    (by simpa [ε,sub_eq_add_neg] using eq) (by simpa [ε] using prod)
  rcases he with z|z
  · rw [ite_eq_left z]
    refine applyG (c:=2.88) (d:=2) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_
    rw [z]
    exact rates.2.2.2.2.1
  · rw [ite_eq_right (by linarith : e ≠ 3)]
    have pos : 0 ≤ e/4 := by linarith
    refine applyG (c:=e/4*4) (d:=e/4*3) (by linarith) (by linarith)
      (by linarith) (by linarith) ?_
    rw [score_scale _ _ _ _ pos]
    linarith only [mul_le_mul_of_nonneg_left rates.2.2.2.2.2 pos]
end
end HarmonicTwo
#print axioms HarmonicTwo.long
#print axioms HarmonicTwo.benchmark
#print axioms HarmonicTwo.short
#print axioms HarmonicTwo.rates

