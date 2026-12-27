import QuarticRoots

/- Evaluating the signed quartic at the two flag values. -/
namespace QuarticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false

variable {z : ℤ} {w : Fin 4 → Qbar} {p : Nat.Primes}

def zflag (z : ℤ) (b : Bool) : ℤ := if b then z else z-1

lemma eps_jet (p : Nat.Primes) (b : Bool) :
    JExact (ε b : PadicAlgCl p.val) 0 0 := by
  cases b
  · exact JExact.one.neg
  · exact JExact.one

lemma sum4 {x : Fin 4 → PadicAlgCl p.val} {m : ℝ}
    (v : VExact p.val (∏ i, x i) m) : ∑ i, padVal (x i) = m := by
  have ne (i : Fin 4) : x i ≠ 0 := fun h => v.ne (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have V (i) := vExact_padVal (ne i)
  rw [Fin.prod_univ_four] at v
  rw [Fin.sum_univ_four]
  exact ((((V 0).mul (V 1)).mul (V 2)).mul (V 3)).unique v

lemma unique_branch {lo hi : ℝ} (x : Fin 4 → ℝ) (lt : lo < hi)
    (tot : ∑ i, x i = hi + 3*lo) (choices : ∀ i, x i = lo ∨ x i = hi) :
    ∃ i, x i = hi ∧ ∀ j, j ≠ i → x j = lo := by
  have ex : ∃ i, x i = hi := by
    by_contra! bad
    have l (i) : x i = lo := (choices i).resolve_right (bad i)
    simp [l] at tot
    linarith
  obtain ⟨i,ei⟩ := ex
  let y (j : Fin 4) := (if j=i then hi-lo else (0:ℝ)) + lo
  have le (j) (_ : j ∈ Finset.univ) : y j ≤ x j := by
    by_cases hj : j=i
    · simp [y,hj,ei]
    · simp only [y,ite_eq_right hj,zero_add]
      rcases choices j with u|u <;> rw [u]
      exact lt.le
  have ee : ∑ j, y j = ∑ j, x j := by
    rw [tot]
    simp [y,Finset.sum_add_distrib]
    ring
  refine ⟨i,ei,fun j hj => ?_⟩
  have e := (Finset.sum_eq_sum_iff_of_le le).mp ee j (Finset.mem_univ _)
  simpa [y,hj] using e.symm

lemma Factored.unit (h : Factored z w)
    (σ : Qbar →+* PadicAlgCl p.val) (hp : p.val ≠ 3) (i : Fin 4) :
    VExact p.val (σ (w i)) 0 := by
  have le (j) (_ : j ∈ Finset.univ) : 0 ≤ padVal (σ (w j)) := integral p (h.map σ j)
  have e := Finset.single_le_sum le (Finset.mem_univ i)
  rw [h.sum p σ,ite_eq_right hp,mul_zero] at e
  have v := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))
  rwa [le_antisymm e (le i (Finset.mem_univ _))] at v

lemma Factored.eq_flag (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (i : Fin 4) :
    (σ (w i)-ε b)*(σ (w i)+3*ε b)^3 =
      16*(zflag z b : PadicAlgCl p.val)*(σ (w i))^3 := by
  have r := h.map σ i
  unfold F at r
  cases b <;> simp [ε,zflag] <;> linear_combination r

lemma Factored.prod_flag (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) :
    (∏ i, (σ (w i)-ε b)) = -(ε b)*(16*(zflag z b : PadicAlgCl p.val)) := by
  have r := h.map_int σ (ε b)
  rw [Fin.prod_univ_four] at r ⊢
  cases b <;> simp [F,ε,zflag] at r ⊢ <;> linear_combination r

lemma jet16 (p : Nat.Primes) (hn : z ≠ 0) :
    let e : ℝ := (z.natAbs.factorization p.val : ℝ) + 4*(if p.val=2 then 1 else 0)
    JExact (16*(z:PadicAlgCl p.val)) e (e-1) := by
  have a : JExact (z:PadicAlgCl p.val) (z.natAbs.factorization p.val)
      (z.natAbs.factorization p.val - 1 : ℝ) := by
    rw [Nat.factorization_def _ p.property]
    exact JExact.intCast hn
  have b := ((JExact.two_of (VExact.two (p:=p.val))).pow_loss 4)
  have c := a.mul_loss b
  norm_num only [Nat.cast_ofNat,show (2:PadicAlgCl p.val)^4 = 16 by norm_num] at c
  rwa [mul_comm] at c

lemma Factored.flag_two (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val)
    (hp : p.val=2) (b : Bool) (hn : zflag z b ≠ 0) :
    let e : ℝ := (zflag z b).natAbs.factorization p.val
    ∃ C : PadicAlgCl p.val, JExact C (e+4) (e+4-1) ∧
      (∀ i, (σ (w i)-ε b)*(σ (w i)+3*ε b)^3 = C*(σ (w i))^3) ∧
      VExact p.val (∏ i, (σ (w i)-ε b)) (e+4) := by
  have c := jet16 p hn
  simp only [ite_eq_left hp,mul_one] at c
  refine ⟨_,c,h.eq_flag σ b,?_⟩
  rw [h.prod_flag σ b]
  simpa only [zero_add] using (eps_jet p b).val.neg.mul c.val

lemma Factored.flag_odd (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val)
    (hp : p.val≠2) (b : Bool) (hn : zflag z b ≠ 0) :
    let e : ℝ := (zflag z b).natAbs.factorization p.val
    ∃ C : PadicAlgCl p.val, JExact C e (e-1) ∧ JBound C 0 0 ∧
      (∀ i, (σ (w i)-ε b)*(σ (w i)+3*ε b)^3 = C*(σ (w i))^3) ∧
      VExact p.val (∏ i, (σ (w i)-ε b)) e := by
  have c := jet16 p hn
  simp only [ite_eq_right hp,mul_zero,add_zero] at c
  refine ⟨_,c,?_,h.eq_flag σ b,?_⟩
  · simpa only [Int.cast_mul,Int.cast_ofNat] using (JBound.intCast (p:=p.val) (16*zflag z b))
  · rw [h.prod_flag σ b]
    simpa only [zero_add] using (eps_jet p b).val.neg.mul c.val

lemma Factored.flag_away (h : Factored z w) (σ : Qbar →+* PadicAlgCl p.val)
    (hp : p.val≠2) (hn : z ≠ 0) (hn' : z-1 ≠ 0)
    (he : z.natAbs.factorization p.val = 0) (he' : (z-1).natAbs.factorization p.val = 0) :
    ∃ C D : PadicAlgCl p.val, JExact C 0 0 ∧ VExact p.val D 0 ∧
      (∀ i, (σ (w i)-1)*(σ (w i)+3)^3 = C*(σ (w i))^3) ∧
      (∀ i, (σ (w i)+1)*(σ (w i)-3)^3 = D*(σ (w i))^3) := by
  obtain ⟨C,c,c',eq,_⟩ := h.flag_odd σ hp true hn
  obtain ⟨D,d,_,eq',_⟩ := h.flag_odd σ hp false hn'
  simp only [zflag,ite_true,ite_false,Bool.false_eq_true,he,he',Nat.cast_zero] at c d
  refine ⟨C,D,c'.exact c.val,d.val,?_,?_⟩
  · simpa [ε] using eq
  · simpa [ε,sub_eq_add_neg] using eq'

end
end QuarticGlobal
#print axioms QuarticGlobal.sum4
#print axioms QuarticGlobal.unique_branch
#print axioms QuarticGlobal.Factored.flag_two
#print axioms QuarticGlobal.Factored.flag_odd
#print axioms QuarticGlobal.Factored.flag_away

