import OrderJet

/- The binary estimate for each signed factor of the square-root family. -/
namespace OcticTwo
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {p : Nat.Primes} {w s C : PadicAlgCl p.val} {e : ℝ}

private lemma unit (hp : p.val = 2) (he : 0 < e) (hs : JExact s 0 0)
    (hc : VExact p.val C e)
    (eq : (w-s)*(w+3*s)^3 = C*w^3) : VExact p.val w 0 := by
  have threeV : VExact p.val (3:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (by omega : p.val ≠ 3), Nat.cast_ofNat] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have t : VExact p.val (3*s) 0 := by simpa using threeV.mul hs.val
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


theorem numeric (flag : Bool) :
    3*(if flag then 0.54997 else 0.25052) ≤
      score 3.87 (hex.weightLog flag) 3 2 := by
  cases flag <;> simp [score,weightLog] <;> beal_num

theorem local_bound (hp : p.val=2) (flag : Bool) (m : ℕ) (hm : m=0 ∨ 3 ≤ m)
    (hc : JExact C (if m=0 then 3 else (m:ℝ)+2) ((if m=0 then 3 else (m:ℝ)+2)-1))
    (roots : Fin 4 → PadicAlgCl p.val)
    (eq : ∀ i, (roots i-ε flag)*(roots i+3*ε flag)^3 = C*(roots i)^3)
    (prod : VExact p.val (∏ i,(roots i-ε flag)) (if m=0 then 3 else (m:ℝ)+2)) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (roots i) (d i)) ∧
      (m:ℝ)*(if flag then 0.54997 else 0.25052)-4 ≤ ∑ i,d i := by
  by_cases low : m<5
  · let t := if m=0 then (3:ℝ) else m+2
    have alt : t=3 ∨ t=5 ∨ t=6 := by
      have : m=0 ∨ m=3 ∨ m=4 := by omega
      rcases this with z|z|z <;> norm_num [t,z]
    have hs : JExact (ε flag : PadicAlgCl p.val) 0 0 := by
      cases flag
      · exact JExact.one.neg
      · exact JExact.one
    have hw (i : Fin 4) := unit hp (e:=t) (by rcases alt with z|z|z <;> linarith)
      hs hc.val (eq i)
    refine ⟨_,fun i => OrderJet.binary_low hp hs alt (hw i) hc (eq i) 3.87,?_⟩
    have : m=0 ∨ m=3 ∨ m=4 := by omega
    rcases this with z|z|z <;> cases flag <;> norm_num [t,z,Finset.sum_const]
  have high : 5 ≤ m := by omega
  have ne : m≠0 := by omega
  let u := (m:ℝ)-2
  have alt : u=3 ∨ 4≤u := by
    unfold u
    rcases (show m=5 ∨ 6≤m by omega) with v|v
    · left;norm_num [v]
    · right; linarith [show (6:ℝ) ≤ m by exact_mod_cast v]
  have shift : (if m=0 then 3 else (m:ℝ)+2) = u+4 := by
    rw [ite_eq_right ne]
    unfold u
    ring
  rw [shift] at hc prod
  have ge : 3 ≤ u := by rcases alt with h|h <;> linarith
  have pos : 0 ≤ u/3 := by linarith
  have gain := mul_le_mul_of_nonneg_left (numeric flag) pos
  rw [← score_scale _ _ _ _ pos] at gain
  obtain ⟨d,ad,tot⟩ := HarmonicTwo.benchmark (e:=u) hp flag alt hc roots eq prod
    (by linarith) (by linarith) (by linarith) (by linarith) gain
  refine ⟨d,ad,?_⟩
  rw [tot]
  unfold u
  cases flag <;> norm_num <;> linarith

end
end OcticTwo

#print axioms OcticTwo.numeric
#print axioms OcticTwo.local_bound
