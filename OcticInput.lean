import Finish93
import QuarticPlaces
import Ordinary

namespace OcticInput
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {p : Nat.Primes} {x : PadicAlgCl p.val} {m : ℝ} {B : ℤ}

lemma intVal (p : Nat.Primes) (nz : B ≠ 0) :
    JExact (B:PadicAlgCl p.val) (B.natAbs.factorization p.val)
    (B.natAbs.factorization p.val - 1 : ℝ) := by
  rw [Nat.factorization_def _ p.property]
  exact JExact.intCast nz

lemma root (h : x^2 = (B:PadicAlgCl p.val)) (nz : B ≠ 0) (hf : Nat.Full 2 B.natAbs) :
    (JExact x 0 (-(if p.val=2 then 1 else 0))) ∨
    ∃ a : ℝ, 1 ≤ a ∧ JExact x a (-(if p.val=2 then 1 else 0)) := by
  have nx := Int.natAbs_ne_zero.mpr nz
  have two : VExact p.val ((2:ℕ):PadicAlgCl p.val) (if p.val=2 then 1 else 0) := by
    simpa only [Nat.cast_ofNat] using (VExact.two (p:=p.val))
  have bx := intVal p nz
  by_cases d : p.val ∣ B.natAbs
  · have hi := (p.property.pow_dvd_iff_le_factorization nx).mp
      (hf _ (Nat.mem_primeFactors.mpr ⟨p.property,d,nx⟩))
    have hi' : 2 ≤ (B.natAbs.factorization p.val:ℝ) := by exact_mod_cast hi
    rw [← h] at bx
    have ht := bx.of_pow two
    push_cast at ht
    exact .inr ⟨_,by linarith,ht.mono (by linarith)⟩
  rw [Nat.factorization_eq_zero_of_not_dvd d,Nat.cast_zero] at bx
  have u := (JBound.intCast B).exact bx.val
  rw [← h] at u
  have ux := (u.mono (show 0-0 ≤ (0:ℝ) by linarith)).of_pow two
  exact .inl (by simpa using ux)

lemma prod (h : x^2 = (B:PadicAlgCl p.val)) (hn : B-1 ≠ 0) :
    JExact ((x+1)*(x-1)) ((B-1).natAbs.factorization p.val)
      ((B-1).natAbs.factorization p.val - 1 : ℝ) := by
  rw [show (x+1)*(x-1) = ((B-1:ℤ):PadicAlgCl p.val) by push_cast; rw [← h];ring]
  exact intVal p hn

lemma marked_base (d : ℝ) (hd : d=0 ∨ d=1) (hm : 3 ≤ m)
    (h2 : VExact p.val (2:PadicAlgCl p.val) d)
    (hp : JExact ((x+1)*(x-1)) m (m-1)) :
    (VExact p.val (x+1) (m-d) ∧ VExact p.val (x-1) d) ∨
    (VExact p.val (x-1) (m-d) ∧ VExact p.val (x+1) d) := by
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hp.val.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul hp.val.ne)
  have eq := (ha.mul hb).unique hp.val
  have sub : VExact p.val ((x+1)-(x-1)) d := by convert h2 using 1;ring
  have ne : a ≠ b := by
    intro he; subst b
    have le := sub.bound_iff.mp (ha.bound.sub hb.bound)
    rcases hd with rfl | rfl <;> linarith
  have f := (ha.sub_of_ne hb ne).unique sub
  rcases min_choice a b with e|e
  · right
    exact ⟨by rwa [show m-d=b by linarith], by rwa [show d=a by linarith]⟩
  · left
    exact ⟨by rwa [show m-d=a by linarith], by rwa [show d=b by linarith]⟩

lemma marked_jet {d : ℝ} (hm : 3 ≤ m) (hd1 : d ≤ 1)
    (h2 : VExact p.val (2:PadicAlgCl p.val) d)
    (hp : JExact ((x+1)*(x-1)) m (m-1))
    (ha : VExact p.val (x+1) (m-d)) (hb : VExact p.val (x-1) d) :
    JExact (x+1) (m-d) (m-d-1) := by
  have hx : VExact p.val x 0 := by
    have a := ha.sub_of_ne (JExact.one (p:=p.val)).val (by linarith)
    rw [add_sub_cancel_right,min_eq_right (by linarith)] at a
    exact a
  refine ⟨ha,fun j => ?_⟩
  have jo := (j.proxy ha.bound).mul (j.proxy hb.bound)
  have main := (jo.der_iff (show m-1 ≤ m-d+d by linarith)).mp (hp.der j)
  have hneg : JBound (-2:PadicAlgCl p.val) 0 0 := by
    simpa only [Nat.cast_ofNat] using (JBound.natCast (p:=p.val) 2).neg
  have t := (j.add_err (ha.bound.mono (by linarith : 0 ≤ m-d)) hneg.val).add (hneg.der j)
  rw [sub_add_cancel, show x + 1 + -2 = x-1 by ring] at t
  have v := ha.coe.bound.mul t
  apply (h2.mul hx).coe.cancel_left
  rw [show d+0+(m-d-1)=m-1 by ring]
  apply (main.sub (v.mono (by linarith))).congr
  simp only [PadicComplex.coe_eq,map_mul,map_ofNat,map_add,map_sub,map_one]
  ring

def shift (p : Nat.Primes) : ℝ := if p.val=2 then 1 else 0

lemma eight (p : Nat.Primes) : JExact (8:PadicAlgCl p.val) (3*shift p) (3*shift p-1) := by
  have h := ((JExact.two_of (VExact.two (p:=p.val))).pow_loss 3)
  norm_num only [Nat.cast_ofNat,show (2:PadicAlgCl p.val)^3 = 8 by norm_num] at h
  exact h

lemma negflag (b : Bool) (x : PadicAlgCl p.val) : 8*(-x+ε (!b)) = -(8*(x+ε b)) := by
  cases b <;> simp [ε] <;> ring

lemma select (hm : 3 ≤ m) (h : JExact ((x+1)*(x-1)) m (m-1)) :
    ∃ b : Bool, JExact (8*(x+ε b)) (m+2*shift p) (m+2*shift p-1) := by
  have hd : shift p = 0 ∨ shift p = 1 := by unfold shift; split <;> simp
  have hd1 : shift p ≤ 1 := by rcases hd with h|h <;> linarith
  have ht : VExact p.val (2:PadicAlgCl p.val) (shift p) := VExact.two
  have key (r : PadicAlgCl p.val) (hr : JExact (r+1) (m-shift p) (m-shift p-1)) :
      JExact (8*(r+1)) (m+2*shift p) (m+2*shift p-1) := by
    have g := (eight p).mul_loss hr
    rwa [show 3*shift p+(m-shift p)=m+2*shift p by ring] at g
  rcases marked_base _ hd hm ht h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨true,key x (marked_jet hm hd1 ht h ha hb)⟩
  have h' : JExact ((-x+1)*(-x-1)) m (m-1) := by
    rwa [show (-x+1)*(-x-1)=(x+1)*(x-1) by ring]
  have a' : VExact p.val (-x+1) (m-shift p) := by
    rw [show -x+1=-(x-1) by ring]
    exact ha.neg
  have b' : VExact p.val (-x-1) (shift p) := by
    rw [show -x-1=-(x+1) by ring]
    exact hb.neg
  have e := (key (-x) (marked_jet hm hd1 ht h' a' b')).neg
  rw [show -(8*(-x+1))=8*(x+ -1) by ring] at e
  exact ⟨false,e⟩

lemma away (h : x^2 = (B:PadicAlgCl p.val)) (nz : B ≠ 0) (hf : Nat.Full 2 B.natAbs)
    (prod0 : VExact p.val ((x+1)*(x-1)) 0) :
    (JBound x 1 (-shift p) ∨ JExact x 0 (-shift p)) ∧
    (VExact p.val (x+1) 0 ∧ VExact p.val (x-1) 0) := by
  have alt : JBound x 1 (-shift p) ∨ JExact x 0 (-shift p) := by
    rcases root h nz hf with t | ⟨a,ha,t⟩
    · exact .inr t
    · exact .inl (t.bound.mono ha le_rfl)
  have vx : VBound p.val x 0 := alt.elim (fun j => j.val.mono (by norm_num)) (fun j => j.val.bound)
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul prod0.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul prod0.ne)
  have e := (ha.mul hb).unique prod0
  have a0 := ha.bound_iff.mp (vx.add JExact.one.val.bound)
  have b0 := hb.bound_iff.mp (vx.sub JExact.one.val.bound)
  exact ⟨alt,by rwa [show a=0 by linarith] at ha,by rwa [show b=0 by linarith] at hb⟩

lemma awayCoeff (hx : JBound x 1 (-shift p) ∨ JExact x 0 (-shift p))
    (hu : VExact p.val (x+1) 0 ∧ VExact p.val (x-1) 0) (b : Bool) :
    JExact (8*(x+ε b)) (3*shift p) (3*shift p-shift p) := by
  have hs : shift p = 0 ∨ shift p = 1 := by unfold shift; split <;> simp
  have le : 0 ≤ shift p := by rcases hs with h|h <;> linarith
  have j : JBound x 0 (-shift p) := hx.elim (fun t => t.mono (by norm_num) le_rfl) (fun t => t.bound)
  have u : VExact p.val (x+ε b) 0 := by
    cases b
    · simpa only [ε, Bool.false_eq_true,ite_false,← sub_eq_add_neg] using hu.2
    · exact hu.1
  have e := (j.add ((eps_jet p b).bound.mono le_rfl (by linarith))).exact u
  have a : JExact (8:PadicAlgCl p.val) (3*shift p) (3*shift p-shift p) := by
    rcases hs with he | he
    · rw [he,mul_zero,sub_zero]
      have av := (eight p).val
      rw [he, mul_zero] at av
      exact (show JBound (8:PadicAlgCl p.val) 0 0 by
        simpa only [Nat.cast_ofNat] using (JBound.natCast (p:=p.val) 8)).exact av
    · simpa only [he] using eight p
  have ee := a.mul_loss (e.mono (show 0-shift p ≤ -shift p by linarith))
  rwa [add_zero] at ee
end
end OcticInput
#print axioms OcticInput.select
#print axioms OcticInput.away
#print axioms OcticInput.awayCoeff
