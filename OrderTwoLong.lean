import OrderJet
import CubeLocal

namespace CubePair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal OrderJet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LongTwo
variable {p : Nat.Primes} {w C : PadicAlgCl p.val}

private lemma active_test (hp : 3 < p.val)
    (hj : JBound (w - (-1)) 2 (2-1)) :
    hex.Local p q w 0.372 := by
  have ge : (0.372:ℝ) ≤ score q (hex.weightLog false) 1.53 1 := by
    simp [score,weightLog,q]
    beal_num
  have zero : hex.vf p.val false = 0 := by norm_num [vf,vd,wild,n,show p.val ≠ 3 by omega]
  have z : hex.depth p.val false 2 = 2 := by
    rw [depth,zero]
    norm_num [vd,wild,n,show p.val ≠ 3 by omega]
  refine Local.active (m:=2) false 1.53 1 hj ?_ (by rw [z];norm_num) (by rw [z];norm_num)
    (by norm_num) (by norm_num) ?_
  · norm_num [wild,vd,n,show p.val ≠ 3 by omega]
  · simpa only [zero,mul_zero,zero_add] using ge

private lemma odd (hw : VExact p.val w 0) (hp : 3 < p.val)
    (hc : JExact C 2 (2-1)) (eq : (w-(-1))*(w+3*(-1))^3=C*w^3) :
    hex.Local p q w (-1/3) ∧
    (padVal (w-(-1)) ≠ 0 → hex.Local p q w 0.372) := by
  have hs : JExact (-1:PadicAlgCl p.val) 0 0 := JExact.one.neg
  obtain ⟨a,b,hx,hy,dep,ha,hb⟩ := vals hs hw (by omega) hc eq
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
  rw [show w+3*(-1)-(w-(-1))= -4 by ring] at z
  have lo := h4.neg.bound_iff.mp z
  have alt : a=0 ∨ b=0 := by
    rcases min_choice b a with h|h <;> rw [h] at lo
    · right;linarith
    · left;linarith
  have h1 : VExact p.val (w-3*(-1)) 0 := by
    rcases alt with h|h
    · have t := (h2.mul h3).add_of_lt hy.bound (by linarith)
      rwa [show (2*3)+(w+3*(-1))=w-3*(-1) by ring,zero_add] at t
    · have t := h2.add_of_lt hx.bound (by linarith)
      rwa [show (2:PadicAlgCl p.val)+(w-(-1))=w-3*(-1) by ring] at t
  have v : JBound (4:PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using JBound.natCast (p:=p.val) 4
  have vv : JBound (4*(-1):PadicAlgCl p.val) 0 0 := by simpa using v.neg
  have j := proxy_bound hs hw hx hy h1 (vv.mono (by linarith) (by linarith))
    hc eq dep (by linarith) ha
  refine ⟨inactive_test hs (by omega) (by norm_num) ha hw (j.mono le_rfl (by linarith)),?_⟩
  rw [hx.padVal]
  intro hn
  have h := alt.resolve_left hn
  exact active_test hp (j.mono (by linarith) (by linarith))


end LongTwo

/-- The cost of a prime of exact order two on the long side, before division by four. -/
theorem long_two {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (_h0 : z ≠ 0) (h1 : z-1 ≠ 0) (p : Nat.Primes) (hp : p.val ≠ 3)
    (σ : Qbar →+* PadicAlgCl p.val) (e : (z-1).natAbs.factorization p.val=2) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (σ (w i)) (d i)) ∧ -0.628 ≤ ∑ i, d i := by
  by_cases p2 : p.val=2
  · obtain ⟨C,hc,eq,_⟩ := h.flag_two σ p2 false h1
    simp only [zflag,ite_false,Bool.false_eq_true,e,Nat.cast_ofNat,show (2:ℝ)+4=6 by norm_num] at hc
    refine ⟨fun _ => 0,fun i => ?_,by norm_num⟩
    simpa using OrderJet.binary_low p2 (eps_jet p false) (e:=6) (by norm_num)
      (h.unit σ hp i) hc (eq i) q
  obtain ⟨C,hc,_,eq,prod⟩ := h.flag_odd σ p2 false h1
  simp only [zflag,ite_false,Bool.false_eq_true,e,Nat.cast_ofNat] at hc prod
  have low := p.property.two_le
  have data (i : Fin 4) := LongTwo.odd (h.unit σ hp i) (by omega) hc (eq i)
  have tot := sum4 prod
  have ex : ∃ i, padVal (σ (w i)-(-1)) ≠ 0 := by
    by_contra! no
    simp only [ε,Bool.false_eq_true,ite_false,no,Finset.sum_const_zero] at tot
    norm_num at tot
  obtain ⟨i,hi⟩ := ex
  refine ⟨fun j => (if j=i then 0.372+1/3 else 0) - 1/3,?_,?_⟩
  · intro j
    by_cases hj : j=i
    · subst j
      simpa only [ite_true,add_sub_cancel_right] using (data i).2 hi
    · simpa only [ite_eq_right hj,zero_sub,neg_div] using (data j).1
  · rw [Finset.sum_sub_distrib]
    norm_num

end
end CubePair

#print axioms CubePair.long_two

