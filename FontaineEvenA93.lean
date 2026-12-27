import FontaineBinaryChart93

/-! The even-A binary branch. Work directly over the completion using
the two nearby factors, without assuming a rational square-root lift. -/
namespace Fontaine93.Binary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t U ε ζ ω x y : ℂ_[p]} {a : ℤ} {m r d : ℝ}

theorem chooseEven (hp : p.val=2) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1) :
    ∃ ε : ℂ_[p], ε^2=1 ∧ VExact p.val (X+ε) (m-1) ∧ VExact p.val (X-ε) 1 := by
  have hs : (X+1)*(X-1)=(a:ℂ_[p]) := by linear_combination hX
  rw [← hs] at ha
  obtain ⟨h,hx⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul ha.ne)
  obtain ⟨r,hy⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul ha.ne)
  have hj := (hx.mul hy).unique ha
  have hk : VExact p.val (X+1-(X-1)) 1 := by
    rw [show X+1-(X-1)=2 by ring]; exact two hp
  rcases difference hx hy hk with g|g|g
  · linarith
  · have h' : h=1 := g.1
    have r' : r=m-1 := by linarith
    rw [h'] at hx
    rw [r'] at hy
    exact ⟨-1,by norm_num,by simpa only [sub_eq_add_neg] using hy,by simpa using hx⟩
  · have r' : r=1 := g.1
    have h' : h=m-1 := by linarith
    rw [h'] at hx
    rw [r'] at hy
    exact ⟨1,by norm_num,hx,hy⟩

theorem smallD (hp : p.val=2) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (he : ε^2=1) (hy : VExact p.val (X+ε) (m-1)) (hz : VExact p.val (X-ε) 1) :
    VBound p.val (F.D (X+ε)) (m-2) := by
  have ux := (unitSign he).neg.add_of_lt hy.bound (by linarith)
  rw [show -ε+(X+ε)=X by ring] at ux
  have h2 : VExact p.val (2*X) 1 := by simpa using (two hp).mul ux
  have hs : VBound p.val (F.D (X-ε)-F.D (X+ε)) 0 := by
    have h := D_shift F (hy.bound.mono (show 0 ≤ m-1 by linarith))
      (hy:=((two hp).mul (unitSign he)).neg.bound.mono (show 0 ≤ 1+0 by norm_num))
      (by
        rcases sq_eq_one_iff.mp he with e|e
        · simpa [e] using intD F (-2)
        · simpa [e] using intD F 2)
    rwa [show X+ε+-(2*ε)=X-ε by ring] at h
  have log := logRule F hy.ne hz.ne
  change VBound p.val _ 0 at log
  rw [show (X+ε)*(X-ε)=(a:ℂ_[p]) by linear_combination hX-he] at log
  have v := (intLog F ha).sub (log.mono (show (-1:ℝ) ≤ 0 by norm_num))
  have h := (hy.bound.mul hz.bound).mul v
  have l := hy.bound.mul hs
  apply h2.cancel_left
  have j := (h.mono (show 1+(m-2) ≤ m-1+1+-1 by linarith)).sub
    (l.mono (by linarith))
  simp only [← mul_logD F] at j ⊢
  apply j.congr
  ring

theorem evenAQ (hp : p.val=2) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (he : ε^2=1) (hy : VExact p.val (X+ε) (m-1)) (hz : VExact p.val (X-ε) 1) :
    VExact p.val (8*(X+ε)) (m+2) ∧ VBound p.val (logD F (8*(X+ε))) (-1) := by
  have h := (smallD F hp hm ha hX he hy hz).div hy
  rw [show m-2-(m-1)= -1 by ring] at h
  have hv := (eight hp).mul hy
  rw [show 3+(m-1)=m+2 by ring] at hv
  exact ⟨hv,Chart93.log_factor (logRule F) (eight hp).ne hy.ne (eightLog F hp) h⟩

def Cases (m : ℕ) (h d : ℝ) : Prop :=
    (m=3 ∧ h=5/4 ∧ d= -1/2) ∨
    (m=4 ∧ h=3/2 ∧ d=1) ∨
    (m=5 ∧ h=7/4 ∧ d=1/2) ∨
    (6≤m ∧ h=2 ∧ d=1) ∨
    (7≤m ∧ h=(m:ℝ)-4 ∧ d=(m:ℝ)-5)

theorem intLog4 (hp : p.val=2) (ha : VExact p.val (a:ℂ_[p]) 4) :
    VBound p.val (logD F (a:ℂ_[p])) 0 := by
  have hn : a ≠ 0 := fun h => ha.ne (by simp [h])
  have hv := (VExact.intCast (p:=p.val) hn).coe
  simp only [PadicComplex.coe_eq,map_intCast] at hv
  have v : padicValNat p.val a.natAbs = 4 := by
    have k := hv.unique ha
    unfold padicValInt at k
    exact_mod_cast k
  have div : p.val^4 ∣ a.natAbs := by rw [← v]; exact pow_padicValNat_dvd
  have dv := Int.natCast_dvd.mpr div
  rw [hp] at dv
  norm_num at dv
  obtain ⟨b,hb⟩ := dv
  have e : (a:ℂ_[p])=16*(b:ℂ_[p]) := by exact_mod_cast hb
  rw [e] at ha ⊢
  have v16 : VExact p.val (16:ℂ_[p]) 4 := by
    have j := (four hp).mul (four hp)
    norm_num at j
    exact j
  have vb := ha.div v16
  rw [mul_div_cancel_left₀ _ v16.ne,sub_self] at vb
  have lb : VBound p.val (logD F (b:ℂ_[p])) 0 := by simpa [logD] using (intD F b).div vb
  have l16 : VBound p.val (logD F 16) 0 := by
    have j := logRule F (four hp).ne (four hp).ne
    change VBound p.val _ 0 at j
    rw [show (4:ℂ_[p])*4=16 by norm_num] at j
    simpa using (j.add (fourLog F hp)).add (fourLog F hp)
  have j := logRule F v16.ne vb.ne
  change VBound p.val _ 0 at j
  simpa using (j.add lb).add l16

theorem strongQ (hp : p.val=2) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (he : ε^2=1) (hy : VExact p.val (X+ε) (m-1)) (hz : VExact p.val (X-ε) 1)
    (hla : VBound p.val (logD F (a:ℂ_[p])) 0) :
    VBound p.val (logD F (8*(X+ε))) 0 := by
  have hd := smallD F hp hm ha hX he hy hz
  have v2 : VExact p.val (2*(-ε)) 1 := by simpa using (two hp).mul (unitSign he).neg
  have v4 : VExact p.val (4*(-ε)) 2 := by simpa using (four hp).mul (unitSign he).neg
  have d2 : VBound p.val (F.D (2*(-ε))) 0 := by
    rcases sq_eq_one_iff.mp he with e|e
    · simpa [e] using intD F (-2)
    · simpa [e] using intD F 2
  have l2 := d2.div v2
  change VBound p.val (logD F (2*(-ε))) _ at l2
  have d4 := fourSignD F hp (show (-ε)^2=1 by rw [neg_sq,he])
  have l4 : VBound p.val (logD F (4*(-ε))) 0 := by simpa [logD] using d4.div v4
  have l8 := logRule F v2.ne v4.ne
  change VBound p.val _ 0 at l8
  rw [show 2*(-ε)*(4*(-ε))=8 by linear_combination 8*he] at l8
  have lz : VBound p.val (logD F (X-ε)-logD F (2*(-ε))) 0 := by
    have h := add_err F v2.bound (hy.bound.mono (by linarith))
    rw [show 2*(-ε)+(X+ε)=X-ε by ring] at h
    have j := (h.add (hd.mono (by linarith))).sub ((hy.bound.mul l2).mono (by linarith))
    simp only [← mul_logD F] at j
    apply hz.cancel_left
    rw [add_zero]
    apply j.congr
    ring
  have h1 := logRule F hy.ne hz.ne
  change VBound p.val _ 0 at h1
  rw [show (X+ε)*(X-ε)=(a:ℂ_[p]) by linear_combination hX-he] at h1
  have h2 := logRule F (eight hp).ne hy.ne
  change VBound p.val _ 0 at h2
  apply (((h2.add (l8.add l4)).add (hla.sub h1)).sub lz).congr
  ring

/-- Reuse all the algebraic estimates with their actual valuation inputs. -/
theorem deriveChart {h e : ℝ} {Q : ℂ_[p]}
    (hp : p.val=2) (hs : ε^2=1) (hz : ζ^2+ζ+1=0)
    (hq : Q ≠ 0) (he : e ≤ 0) (hl : VBound p.val (logD F Q) e)
    (rel : (t-ε)*(t+3*ε)^3=Q*t^3) (ht : VExact p.val t 0)
    (hw : VExact p.val (t-ε) h) (hv : VExact p.val (t+3*ε) r)
    (hu : U^3=t) (hh : 1 < h) (hd : d ≤ h)
    (h1 : 2+d ≤ h+r+e) (h2 : 2+d ≤ h+h) :
    Chart F ε ζ U h d := by
  have u2 : VExact p.val (2*ε) 1 := by simpa using (two hp).mul (unitSign hs)
  have n := u2.neg.add_of_lt hw.bound hh
  rw [show -(2*ε)+(t-ε)=t-3*ε by ring] at n
  have ej := Jet93.log_sum (depth p) (logD F) (logRule F) hw.ne hv.ne ht.ne hq rel he hl
  have data : Jet93.Data (depth p) (logD F) (t-ε) (t+3*ε) t (t-3*ε) h r 0 1 0 e :=
    ⟨Jet93.multiplier t ε,hw.bound,hv.bound,ht.bound,exactDepth n,(three hp).bound,ej⟩
  have h4 : VExact p.val (4*ε) 2 := by simpa using (four hp).mul (unitSign hs)
  have hvw : VBound p.val (F.D (t+3*ε)-F.D (t-ε)) (min h 2) := by
    have v := add_err F (hw.bound.mono (min_le_left h 2)) (h4.bound.mono (min_le_right ..))
    rw [show t-ε+4*ε=t+3*ε by ring] at v
    simpa using v.add ((fourSignD F hp hs).mono (min_le_right ..))
  have htw : VBound p.val (F.D t-F.D (t-ε)) 0 := by
    simpa using D_shift F (hw.bound.mono (by linarith)) (unitSign hs).bound (signD F hs)
  have dw : VBound p.val (F.D (t-ε)) d := by
    simp only [← mul_logD F] at hvw htw ⊢
    exact Jet93.substitute_W data hvw htw (by linarith)
      (by rcases min_choice h 2 with q|q <;> rw [q] <;> linarith) (by linarith)
  have dt : VBound p.val (F.D t) (min 0 d) := by
    simpa using (htw.mono (min_le_left 0 d)).add (dw.mono (min_le_right ..))
  obtain ⟨vu,du⟩ := cubeD F hp hu ht (min_le_left ..) dt
  refine chart F hp (by linarith) hs hz vu ⟨vu.bound,du⟩ ?_ hd ?_
  · rwa [hu]
  · rwa [hu]

theorem evenAFamily {m : ℕ} (hp : p.val=2) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (hs : ε^2=1) (hy : VExact p.val (X+ε) (m-1:ℝ)) (hz : ζ^2+ζ+1=0)
    (ht : t^4-8*X*t^3+18*t^2-27=0) (hu : U^3=t) :
    ∃ h d : ℝ, VExact p.val (t-ε) h ∧ Chart F ε ζ U h d ∧ Cases m h d := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hZ : VExact p.val (X-ε) 1 := by
    have h := ha.div hy
    rw [show (a:ℂ_[p])=(X+ε)*(X-ε) by linear_combination -hX+hs,
      mul_div_cancel_left₀ _ hy.ne,show (m:ℝ)-(m-1)=1 by ring] at h
    exact h
  obtain ⟨hq,hl⟩ := evenAQ F hp hm' ha hX hs hy hZ
  have rel := sub_eq_zero.mp ((Jet93.factorization t X ε hs).trans ht)
  obtain ⟨vt,h,r,hw,hv,br⟩ := rootDepth hp hs (by linarith) hq rel
  have step (d : ℝ) (hh : 1<h) (hd : d≤h) (h1 : 2+d≤h+r+-1) (h2 : 2+d≤h+h) :
      Chart F ε ζ U h d :=
    deriveChart F hp hs hz hq.ne (by norm_num) hl rel vt hw hv hu hh hd h1 h2
  rcases br with ⟨k,e,g⟩|⟨k,br⟩
  · have m6 : m ≤ 6 := by exact_mod_cast (show (m:ℝ) ≤ 6 by linarith)
    have keys : m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases keys with key|key|key|key
    · have j : (m:ℝ)=3 := by exact_mod_cast key
      refine ⟨h,-1/2,hw,step _ ?_ ?_ ?_ ?_,Or.inl ⟨key,?_,rfl⟩⟩ <;> linarith
    · have j : (m:ℝ)=4 := by exact_mod_cast key
      have a4 : VExact p.val (a:ℂ_[p]) 4 := by rwa [← j]
      have l := strongQ F hp hm' ha hX hs hy hZ (intLog4 F hp a4)
      refine ⟨h,1,hw,deriveChart F hp hs hz hq.ne le_rfl l rel vt hw hv hu
        ?_ ?_ ?_ ?_,Or.inr (Or.inl ⟨key,?_,rfl⟩)⟩ <;> linarith
    · have j : (m:ℝ)=5 := by exact_mod_cast key
      refine ⟨h,1/2,hw,step _ ?_ ?_ ?_ ?_,
        Or.inr (Or.inr (Or.inl ⟨key,?_,rfl⟩))⟩ <;> linarith
    · have j : (m:ℝ)=6 := by exact_mod_cast key
      refine ⟨h,1,hw,step _ ?_ ?_ ?_ ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨key.ge,?_,rfl⟩)))⟩ <;> linarith
  · have m7 : 7 ≤ m := by exact_mod_cast (show (6:ℝ) < m by linarith)
    have j : (7:ℝ) ≤ m := by exact_mod_cast m7
    rcases br with ⟨e,g⟩|⟨e,g⟩
    · refine ⟨h,(m:ℝ)-5,hw,step _ ?_ ?_ ?_ ?_,
        Or.inr (Or.inr (Or.inr (Or.inr ⟨m7,?_,rfl⟩)))⟩ <;> linarith
    · refine ⟨h,1,hw,step _ ?_ ?_ ?_ ?_,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,e,rfl⟩)))⟩ <;> linarith

end
end Fontaine93.Binary
#print axioms Fontaine93.Binary.chooseEven
#print axioms Fontaine93.Binary.smallD
#print axioms Fontaine93.Binary.intLog4
#print axioms Fontaine93.Binary.strongQ
#print axioms Fontaine93.Binary.evenAFamily
