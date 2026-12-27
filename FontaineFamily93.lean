import FontaineChart93

/-! Actual quartic fibres in the algebraically closed completion. One
close root, three other roots, and explicit integral flags. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t U ε ω ζ : ℂ_[p]} {a : ℤ} {m : ℝ}

def Flag.form (f : Flag) : ℤ := f.i^2+f.i*f.j+f.j^2

theorem explicitFlag (he : ε^2=1) (hz : ζ^2+ζ+1=0) (hw : ω^3=ε) :
    ∃ f : Flag, f.second ζ ω=0 ∧ ((ε=1 ∧ f.form=1) ∨ (ε= -1 ∧ f.form=3)) := by
  have hz3 := zetaCube hz
  have e1 : ε^3 = ε := by rw [pow_succ,he,one_mul]
  have heq : (ω-ε)*(ω-ζ*ε)*(ω-ζ^2*ε) = 0 := by
    rw [mul_assoc,show (ω-ζ*ε)*(ω-ζ^2*ε)=ω^2+ω*ε+ε^2 by
      linear_combination -ω*ε*hz + ε^2*hz3]
    linear_combination hw-e1
  simp only [mul_eq_zero,sub_eq_zero] at heq
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · rcases heq with (rfl|rfl)|rfl
    · exact ⟨⟨0,1,-1,0,by decide⟩,by simp [Flag.second],Or.inl ⟨rfl,by decide⟩⟩
    · refine ⟨⟨1,-1,0,1,by decide⟩,?_,Or.inl ⟨rfl,by decide⟩⟩
      norm_num [Flag.second]
      linear_combination -hz3
    · refine ⟨⟨1,0,0,1,by decide⟩,?_,Or.inl ⟨rfl,by decide⟩⟩
      norm_num [Flag.second]
      linear_combination -ζ*hz3
  · rcases heq with (rfl|rfl)|rfl
    · refine ⟨⟨2,-1,1,0,by decide⟩,?_,Or.inr ⟨rfl,by decide⟩⟩
      norm_num [Flag.second]
      linear_combination 2*hz
    · refine ⟨⟨1,1,0,1,by decide⟩,?_,Or.inr ⟨rfl,by decide⟩⟩
      norm_num [Flag.second]
      linear_combination hz3
    · refine ⟨⟨1,-2,0,1,by decide⟩,?_,Or.inr ⟨rfl,by decide⟩⟩
      norm_num [Flag.second]
      linear_combination ζ*hz3 + 2*hz

section Polynomial
open Polynomial
variable {K : Type*} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem indexProd (M : Multiset K) {n : ℕ} (h : M.card=n) :
    ∃ T : Fin n → K, ∀ z : K, (M.map (fun t => z-t)).prod=∏ i, (z-T i) := by
  rw [← Multiset.length_toList] at h
  subst n
  refine ⟨M.toList.get,fun z => ?_⟩
  have e := Multiset.coe_toList M
  conv_lhs => rw [← e]
  change (List.map (fun t => z-t) M.toList).prod=_
  have r := List.map_ofFn (g:=fun t => z-t) (f:=M.toList.get)
  rw [List.ofFn_get] at r
  rw [r,List.prod_ofFn]
  rfl

theorem splitQuartic (x : K) : ∃ T : Fin 4 → K, ∀ z : K,
    z^4-8*x*z^3+18*z^2-27=∏ i, (z-T i) := by
  let q : Polynomial K := C (-8*x)*Polynomial.X^3+C 18*Polynomial.X^2+C (-27)
  have hq : q.natDegree < (Polynomial.X^4:Polynomial K).natDegree := by
    rw [natDegree_X_pow]
    suffices q.natDegree ≤ 3 by omega
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  have hm := (monic_X_pow 4).add_of_left (degree_lt_degree hq)
  have hs := IsAlgClosed.splits (Polynomial.X^4+q)
  have h4 := hs.natDegree_eq_card_roots.symm.trans
    ((natDegree_add_eq_left_of_natDegree_lt hq).trans (natDegree_X_pow _))
  obtain ⟨T,hT⟩ := indexProd _ h4
  refine ⟨T,fun z => ?_⟩
  rw [← hT,← hs.eval_eq_prod_roots_of_monic hm]
  simp only [q,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

end Polynomial

/-- Additivity of exact valuations over a finite product. -/
theorem exactProd {ι : Type*} {z : ι → ℂ_[p]} {v : ι → ℝ}
    (hz : ∀ i, VExact p.val (z i) (v i)) (s : Finset ι) :
    VExact p.val (∏ i ∈ s, z i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact VExact.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (hz a).mul ih

theorem singleClose (hm : 0 < m) (he : ε^2=1)
    (hx : VExact p.val (8*(X+ε)) m) {T : Fin 4 → ℂ_[p]}
    (hf : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i))
    (hb : ∀ i, SignedBounds F ε (T i) m) :
    ∃! i : Fin 4, VExact p.val (T i-ε) m := by
  classical
  let d := fun i => VExact p.val (T i-ε) m
  have hd (i : Fin 4) : VExact p.val (ε-T i) (if d i then m else 0) := by
    rw [← neg_sub]
    apply VExact.neg
    split
    · assumption
    next h =>
      rcases (hb i).2.2.2 with b|b
      · exact (h b.1).elim
      · exact b.1
  have he3 : ε^3=ε := by rw [pow_succ,he,one_mul]
  have hε : VExact p.val (∏ i, (ε-T i)) m := by
    rw [← hf,← Jet93.factorization ε X ε he,sub_self,zero_mul,zero_sub,he3]
    simpa using (hx.mul (unitSign he)).neg
  have hc := (exactProd hd Finset.univ).unique hε
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hc
  have e : ((Finset.univ.filter d).card:ℝ)=1 := by
    apply mul_right_cancel₀ hm.ne'
    simpa using hc
  have e' : (Finset.univ.filter d).card=1 := by exact_mod_cast e
  simpa [d] using Finset.card_eq_one_iff_existsUnique.mp e'

theorem divIntegral {x y : ℂ_[p]} (hx : Integral F x) (hy : Integral F y)
    (hv : VExact p.val y 0) : Integral F (x/y) := by
  refine ⟨by simpa using hx.1.div hv,?_⟩
  by_cases h : x=0
  · rw [h,zero_div,F.D_zero]
    exact VBound.zero
  have j := Chart93.unit_denominator (logRule F) h hv.ne (exactDepth hv)
    hx.1 (le_refl 0) (by rw [mul_logD];exact hx.2) (by rw [mul_logD]; exact hy.2)
  rw [mul_logD] at j
  exact j

/-- At zero weight choose a unit coefficient, using one of the two
coordinate flags. -/
theorem ordinaryChart (hp : 3 < p.val) (hz : ζ^2+ζ+1=0)
    (hu : Integral F U) :
    ∃ f : Flag, f.form=1 ∧ VExact p.val (f.first ζ U) 0 ∧
      Integral F (f.chart ζ U) := by
  have zi := integralZeta F hp hz
  have a := (integralOne F).sub hu
  have b := zi.sub (zi.sq.mul hu)
  have firstOrSecond :
      VExact p.val (1-U) 0 ∨ VExact p.val (ζ-ζ^2*U) 0 := by
    have h := rhoUnit hp hz
    have i := a.1
    have j := b.1
    have k := zetaUnit hz
    have u := IsUltrametricDist.norm_add_le_max (ζ-ζ^2*U) (-(ζ^2*(1-U)))
    rw [← sub_eq_add_neg,norm_neg,show (ζ-ζ^2*U)-ζ^2*(1-U)=ζ-ζ^2 by ring,norm_mul,norm_pow] at u
    simp only [VExact,VBound,neg_zero,Real.rpow_zero] at h i j k ⊢
    rw [h,k,one_pow,one_mul] at u
    rcases le_max_iff.mp u with g|g
    · exact Or.inr (le_antisymm j g)
    · exact Or.inl (le_antisymm i g)
  have key (f : Flag) (hf : f.form=1) (h : VExact p.val (f.first ζ U) 0) :
      ∃ f : Flag, f.form=1 ∧ VExact p.val (f.first ζ U) 0 ∧
        Integral F (f.chart ζ U) :=
    ⟨f,hf,h,divIntegral F (((integralInt F f.i).mul b).sub ((integralInt F f.j).mul a))
      (f.integralFirst F zi hu) h⟩
  rcases firstOrSecond with h|h
  · exact key ⟨1,0,0,1,by decide⟩ (by decide) (by simpa [Flag.first] using h)
  · exact key ⟨0,1,-1,0,by decide⟩ (by decide) (by simpa [Flag.first] using h)

/-- The algebraic and differential inputs to the two isolated readings.
The height factor is 4/3 for a short flag and 12 for a long one. -/
def CloseChart (ε ζ U : ℂ_[p]) (m : ℝ) : Prop :=
  ∃ ω : ℂ_[p], ω^3=ε ∧ VExact p.val (U-ω) m ∧
    ∃ f : Flag, f.second ζ ω=0 ∧ ((ε=1 ∧ f.form=1) ∨ (ε= -1 ∧ f.form=3)) ∧
      VExact p.val (f.first ζ U) 0 ∧ VExact p.val (f.chart ζ U) m ∧
        VBound p.val (F.D (f.chart ζ U)) (m-1)

theorem hasCloseChart (hp : 3 < p.val) (hm : 0 < m)
    (he : ε^2=1) (hz : ζ^2+ζ+1=0) (hb : SignedBounds F ε t m)
    (h : VExact p.val (t-ε) m) (hu : U^3=t) :
    CloseChart F ε ζ U m := by
  subst t
  obtain ⟨hu,hd⟩ := hb.2.2.1 _ rfl
  have hj : VBound p.val (F.D (U^3-ε)) (m-1) := by
    rcases hb.2.2.2 with h1|h1
    · exact h1.2.2
    · exact (hm.ne' (h.unique h1.1)).elim
  obtain ⟨ω,⟨hw,hc,hg⟩,_⟩ := closeBranch F hp hm he hz hu hd h hj
  obtain ⟨f,hf,hf'⟩ := explicitFlag he hz hw
  exact ⟨ω,hw,hc,f,hf,hf',hg f hf⟩

/-- One sign and one enumeration of the entire quartic fibre, with the
unique close index and the actual charts for every cube root. The
factorization counts roots with multiplicity. -/
theorem largeFamily (hp : 3 < p.val) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (hz : ζ^2+ζ+1=0) :
    ∃ (ε : ℂ_[p]) (T : Fin 4 → ℂ_[p]), ε^2=1 ∧ VExact p.val (X+ε) m ∧
      (∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i)) ∧
      (∀ i, SignedBounds F ε (T i) m) ∧
      (∃! i, VExact p.val (T i-ε) m) ∧
      ∀ i, ∀ U : ℂ_[p], U^3=T i →
        (VExact p.val (T i-ε) m → CloseChart F ε ζ U m) ∧
        (∃ f : Flag, f.form=1 ∧ VExact p.val (f.first ζ U) 0 ∧
          Integral F (f.chart ζ U)) := by
  obtain ⟨ε,he,hx,hb⟩ := quarticLarge F hp hm ha hX
  obtain ⟨T,hT⟩ := splitQuartic X
  have ht (i : Fin 4) : SignedBounds F ε (T i) m := by
    apply hb
    rw [hT]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have h8 : VExact p.val (8*(X+ε)) m := by simpa using (unit8 hp).mul hx
  refine ⟨ε,T,he,hx,hT,ht,singleClose F (by linarith) he h8 hT ht,?_⟩
  intro i U hu
  obtain ⟨hv,hd⟩ := (ht i).2.2.1 U hu
  exact ⟨fun h => hasCloseChart F hp (by linarith) he hz (ht i) h hu,
    ordinaryChart F hp hz ⟨hv.bound,hd⟩⟩

end
end Fontaine93

#print axioms Fontaine93.explicitFlag
#print axioms Fontaine93.splitQuartic
#print axioms Fontaine93.singleClose
#print axioms Fontaine93.ordinaryChart
#print axioms Fontaine93.largeFamily
