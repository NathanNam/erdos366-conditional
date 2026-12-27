import Fontaine93
import DepthCases93
import Chart93
import OAI.NumberTheory.Beal.Jets.Cast

/-! The signed quartic at primes above three. All valuations, signs,
logarithmic errors and first coefficients below are concrete. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {p : Nat.Primes} (F : Fontaine p)
variable {x y X t U ε : ℂ_[p]} {a : ℤ} {m h r : ℝ}

theorem unit2 (hp : 3 < p.val) : VExact p.val (2:ℂ_[p]) 0 := by
  have u := (VExact.prime (p:=p.val) Nat.prime_two).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,ite_eq_right (by omega : p.val ≠ 2)] using u

theorem unit3 (hp : 3 < p.val) : VExact p.val (3:ℂ_[p]) 0 := by
  have u := (VExact.prime (p:=p.val) Nat.prime_three).coe
  simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,ite_eq_right (by omega : p.val ≠ 3)] using u

theorem unit8 (hp : 3 < p.val) : VExact p.val (8:ℂ_[p]) 0 := by
  have h := (unit2 hp).pow 3
  norm_num at h
  exact h

theorem intD (a : ℤ) : VBound p.val (F.D (a:ℂ_[p])) 0 := by
  have h := (JBound.intCast (p:=p.val) a).der (normalized F)
  simpa only [normalized_D,PadicComplex.coe_eq,map_intCast] using h

theorem intLog (ha : VExact p.val (a:ℂ_[p]) m) :
    VBound p.val (logD F (a:ℂ_[p])) (-1) := by
  have hn : a ≠ 0 := fun h => ha.ne (by simp [h])
  have hj := JExact.intCast (p:=p.val) hn
  have hv := hj.val.coe
  have hd := hj.der (normalized F)
  simp only [normalized_D,PadicComplex.coe_eq,map_intCast] at hv hd
  simpa only [sub_right_comm,sub_self,zero_sub] using! (hd.div hv)

theorem unitSign (he : ε^2 = 1) : VExact p.val ε 0 := by
  have h : VExact p.val (ε^2) 0 := he.symm ▸ (VExact.one (K:=ℂ_[p]))
  simpa using h.of_pow (by decide)

theorem signD (he : ε^2=1) : VBound p.val (F.D ε) 0 := by
  rcases sq_eq_one_iff.mp he with e|e
  · simpa [e] using intD F 1
  · simpa [e] using intD F (-1)

theorem sign3D (he : ε^2=1) : VBound p.val (F.D (3*ε)) 0 := by
  rcases sq_eq_one_iff.mp he with e|e
  · simpa [e] using intD F 3
  · simpa [e] using intD F (-3)

theorem difference (hx : VExact p.val x h) (hy : VExact p.val y r)
    (hd : VExact p.val (x-y) m) : DepthCases93.Difference m h r := by
  rcases lt_trichotomy h r with e|e|e
  · have h' := (hx.sub_of_lt hy.bound e).unique hd
    exact Or.inr (Or.inl ⟨h', h' ▸ e.le⟩)
  · subst r
    exact Or.inl ⟨rfl,hd.bound_iff.mp (hx.bound.sub hy.bound)⟩
  · have h' := (hx.sub_of_ne hy e.ne').unique hd
    rw [min_eq_right e.le] at h'
    exact Or.inr (Or.inr ⟨h', h' ▸ e.le⟩)

theorem chooseSign (hp : 3 < p.val) (hm : 0 < m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1) :
    ∃ ε : ℂ_[p], ε^2=1 ∧ VExact p.val (X+ε) m ∧ VExact p.val (X-ε) 0 := by
  have hs : (X+1)*(X-1)=(a:ℂ_[p]) := by linear_combination hX
  rw [← hs] at ha
  obtain ⟨h,hx⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul ha.ne)
  obtain ⟨r,hy⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul ha.ne)
  have hj := (hx.mul hy).unique ha
  have hk : VExact p.val (X+1-(X-1)) 0 := by
    rw [show X+1-(X-1)=2 by ring]; exact unit2 hp
  rcases difference hx hy hk with g|g|g
  · linarith
  · obtain ⟨rfl,_⟩ := g
    rw [zero_add] at hj
    subst r
    exact ⟨-1,by norm_num,by simpa only [sub_eq_add_neg] using hy,by simpa using hx⟩
  · obtain ⟨rfl,_⟩ := g
    rw [add_zero] at hj
    subst h
    exact ⟨1,by norm_num,hx,hy⟩

theorem D_shift (hx : VBound p.val x 0) (hy : VBound p.val y 0)
    (hdy : VBound p.val (F.D y) 0) :
    VBound p.val (F.D (x+y)-F.D x) 0 := by
  simpa using (add_err F hx hy).add hdy

theorem shiftD (hx : VBound p.val x 0) (hy : VBound p.val y 0)
    (hdx : VBound p.val (F.D x) 0) (hdy : VBound p.val (F.D y) 0) :
    VBound p.val (F.D (x+y)) 0 := by
  simpa using (D_shift F hx hy hdy).add hdx

theorem unitSqrtD (hp : 3 < p.val) (hX : X^2=(a:ℂ_[p])+1)
    (hx : VExact p.val X 0) : VBound p.val (F.D X) 0 := by
  have h := Jet93.log_two (logRule F) hx.ne
  change VBound p.val _ 0 at h
  have d : VBound p.val (F.D (X^2)) 0 := by
    rw [hX, ← Int.cast_one (R:=ℂ_[p]), ← Int.cast_add]
    exact intD F _
  have v : VExact p.val (X^2) 0 := by simpa using hx.pow 2
  have h' : VBound p.val (logD F (X^2)) 0 := by simpa [logD] using d.div v
  have h'' : VBound p.val (2 * logD F X) (0+0) := by simpa using h'.sub h
  simpa using hx.bound.mul ((unit2 hp).cancel_left h'')

theorem Q_bound (hp : 3 < p.val) (hm : 0 < m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (he : ε^2=1) (hx : VExact p.val (X+ε) m) (hy : VExact p.val (X-ε) 0) :
    VExact p.val (8*(X+ε)) m ∧ VBound p.val (logD F (8*(X+ε))) (-1) := by
  have ux : VExact p.val X 0 := by
    have j := (unitSign he).neg.add_of_lt hx.bound hm
    rw [show -ε+(X+ε)=X by ring] at j
    exact j
  have dy : VBound p.val (F.D (X-ε)) 0 := by
    rw [sub_eq_add_neg]
    exact shiftD F ux.bound (unitSign he).neg.bound (unitSqrtD F hp hX ux)
      (signD F (by rw [neg_sq,he]))
  have ly : VBound p.val (logD F (X-ε)) 0 := by simpa [logD] using dy.div hy
  have l8 : VBound p.val (logD F 8) 0 := by
    have d8 : VBound p.val (F.D 8) 0 := by simpa using intD F 8
    simpa [logD] using d8.div (unit8 hp)
  have lx := Chart93.log_quotient (logRule F) ha.ne hy.ne (intLog F ha)
    (ly.mono (show (-1:ℝ) ≤ 0 by norm_num))
  rw [show (a:ℂ_[p])/(X-ε)=X+ε by
    apply (div_eq_iff hy.ne).2
    linear_combination -hX + he] at lx
  exact ⟨by simpa using (unit8 hp).mul hx,
    Chart93.log_factor (logRule F) (unit8 hp).ne hx.ne
      (l8.mono (show (-1:ℝ) ≤ 0 by norm_num)) lx⟩

theorem sign3 (hp : 3 < p.val) (he : ε^2=1) :
    VExact p.val (3*ε) 0 := by simpa using (unit3 hp).mul (unitSign he)

theorem unitSignedRoot (hp : 3 < p.val) (hm : 0 ≤ m)
    (he : ε^2=1) {Q : ℂ_[p]} (hQ : VExact p.val Q m)
    (rel : (t-ε)*(t+3*ε)^3=Q*t^3) : VExact p.val t 0 := by
  have hn : t ≠ 0 := by
    intro e
    rw [e,zero_sub,zero_add,zero_pow (by decide),mul_zero] at rel
    exact mul_ne_zero (unitSign he).neg.ne (pow_ne_zero 3 (sign3 hp he).ne) rel
  obtain ⟨τ,ht⟩ := VExact.exists (p:=p.val) hn
  have right := hQ.mul (ht.pow 3)
  rw [← rel] at right
  rcases lt_trichotomy τ 0 with e|e|e
  · have j := (ht.sub_of_lt (unitSign he).bound e).mul
      ((ht.add_of_lt (sign3 hp he).bound e).pow 3)
    have := j.unique right
    norm_num at this
    linarith
  · rwa [e] at ht
  · have j := ((unitSign he).neg.add_of_lt ht.bound e).mul
      (((sign3 hp he).add_of_lt ht.bound e).pow 3)
    rw [add_comm (-ε),← sub_eq_add_neg,add_comm (3*ε)] at j
    have := j.unique right
    norm_num at this
    linarith

theorem unitCubeD (hp : 3 < p.val) (hu : U^3=t)
    (ht : VExact p.val t 0) (hd : VBound p.val (F.D t) 0) :
    VExact p.val U 0 ∧ VBound p.val (F.D U) 0 := by
  subst t
  have hv : VExact p.val U 0 := by simpa using ht.of_pow (by decide)
  have hd' : VBound p.val (U^3 * logD F (U^3)) 0 := by simpa using hd
  have j := Jet93.cube_transfer (logRule F) hv.ne (exactDepth (unit3 hp))
    (exactDepth hv) (show (0:ℝ) ≤ 3*0 by norm_num) hd'
  change VBound p.val _ _ at j
  exact ⟨hv,by simpa using j⟩

/-- Each root t of the signed equation is a unit. This records the two
possible branches and their derivative estimates. -/
def SignedBounds (ε t : ℂ_[p]) (m : ℝ) : Prop :=
  VExact p.val t 0 ∧ VBound p.val (F.D t) 0 ∧
  (∀ U : ℂ_[p], U^3 = t → VExact p.val U 0 ∧ VBound p.val (F.D U) 0) ∧
  ((VExact p.val (t-ε) m ∧ VExact p.val (t+3*ε) 0 ∧
    VBound p.val (F.D (t-ε)) (m-1)) ∨
   (VExact p.val (t-ε) 0 ∧ VExact p.val (t+3*ε) (m/3) ∧
    VBound p.val (F.D (t+3*ε)) 0))

theorem signedBounds (hp : 3 < p.val) (hm : 3 ≤ m)
    (he : ε^2=1) {Q : ℂ_[p]} (hQ : VExact p.val Q m)
    (hdQ : VBound p.val (logD F Q) (-1))
    (rel : (t-ε)*(t+3*ε)^3=Q*t^3) :
    SignedBounds F ε t m := by
  have ht := unitSignedRoot hp (by linarith) he hQ rel
  have hu := (hQ.mul (ht.pow 3))
  rw [← rel] at hu
  norm_num at hu
  have hn := hu.ne
  obtain ⟨h,hw⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hn)
  obtain ⟨r,hv⟩ := VExact.exists (p:=p.val)
    (show t+3*ε ≠ 0 by
      intro h0
      exact hn (by rw [h0,zero_pow (by decide),mul_zero]))
  have sum := (hw.mul (hv.pow 3)).unique hu
  norm_num at sum
  have hdif : VExact p.val ((t-ε)-(t+3*ε)) 0 := by
    rw [show (t-ε)-(t+3*ε)=-(2^2*ε) by ring]
    simpa using (((unit2 hp).pow 2).mul (unitSign he)).neg
  have hw' : VBound p.val (t-ε) 0 := ht.bound.sub (unitSign he).bound
  have htw : VBound p.val (F.D t-F.D (t-ε)) 0 := by
    simpa using D_shift F hw' (unitSign he).bound (signD F he)
  have htv : VBound p.val (F.D t-F.D (t+3*ε)) 0 := by
    simpa using (D_shift F ht.bound (sign3 hp he).bound (sign3D F he)).neg
  have hvw : VBound p.val (F.D (t+3*ε)-F.D (t-ε)) 0 := by simpa using htw.sub htv
  have ej := Jet93.log_sum (depth p) (logD F) (logRule F) hw.ne hv.ne ht.ne hQ.ne
    rel (show (-1:ℝ) ≤ 0 by norm_num) hdQ
  have data (hN : VExact p.val (t-3*ε) 0) :
      Jet93.Data (depth p) (logD F) (t-ε) (t+3*ε) t (t-3*ε) h r 0 0 0 (-1) :=
    ⟨Jet93.multiplier t ε,hw.bound,hv.bound,ht.bound,exactDepth hN,(unit3 hp).bound,ej⟩
  simp only [← mul_logD F] at htw htv hvw
  rcases DepthCases93.odd_root (difference hw hv hdif) sum hm with ⟨e,g⟩|⟨e,g⟩
  · subst h r
    have h2 : VExact p.val (2*ε) 0 := by simpa using (unit2 hp).mul (unitSign he)
    have n := h2.neg.add_of_lt hw.bound (by linarith)
    rw [show -(2*ε)+(t-ε)=t-3*ε by ring] at n
    have dw := Jet93.close_odd (data n) le_rfl hvw htw
    change VBound p.val _ _ at dw
    have dt : VBound p.val (F.D t) 0 := by
      simpa using htw.add (dw.mono (by linarith))
    exact ⟨ht,dt,fun _ eU => unitCubeD F hp eU ht dt,Or.inl ⟨hw,hv,by simpa using dw⟩⟩
  · subst h r
    have h6 : VExact p.val (6*ε) 0 := by
      rw [show (6:ℂ_[p])=2*3 by norm_num,mul_assoc]
      simpa using (unit2 hp).mul (sign3 hp he)
    have n := h6.neg.add_of_lt hv.bound (by linarith)
    rw [show -(6*ε)+(t+3*ε)=t-3*ε by ring] at n
    have dv := Jet93.other_large_prime hm (data n) hvw htv
    change VBound p.val _ _ at dv
    have dt : VBound p.val (F.D t) 0 := by simpa using htv.add dv
    exact ⟨ht,dt,fun _ eU => unitCubeD F hp eU ht dt,Or.inr ⟨hw,hv,by simpa using dv⟩⟩

/-- One sign works simultaneously for every quartic root and each of its
cube roots. No valuation or derivative assumptions on those roots. -/
theorem quarticLarge (hp : 3 < p.val) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1) :
    ∃ ε : ℂ_[p], ε^2=1 ∧ VExact p.val (X+ε) m ∧
      ∀ t : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → SignedBounds F ε t m := by
  obtain ⟨ε,he,hx,hy⟩ := chooseSign hp (by linarith) ha hX
  obtain ⟨hQ,hdQ⟩ := Q_bound F hp (by linarith) ha hX he hx hy
  refine ⟨ε,he,hx,fun t ht => signedBounds F hp hm he hQ hdQ ?_⟩
  exact sub_eq_zero.mp ((Jet93.factorization t X ε he).trans ht)

end
end Fontaine93
#print axioms Fontaine93.quarticLarge
