import OAI.NumberTheory.Beal.Cyclic.FiberNumbers

/- Local gain at the prime three, given the rootwise jet estimates of Three.md.
   The inputs here are in the public OAI.NumberTheory.Beal predicates. -/
namespace Three366

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open Real

noncomputable section
set_option autoImplicit false

/-- The arithmetic-geometric mean inequality bounds the score by its second argument. -/
theorem score_le {q σ c d : ℝ} (hq : 1 < q) (hσ : 0 ≤ σ)
    (hd : 0 ≤ d) (hcd : d ≤ c) : score q σ c d ≤ d := by
  have qp : 0 ≤ q := by linarith
  have cd : 0 ≤ 2*c-d := by linarith
  have qd := mul_nonneg qp hd
  have h : exp (-σ/2)*√q*√(d*(2*c-d)) ≤ √(q*d)*√(2*c-d) := by
    rw [sqrt_mul hd,sqrt_mul qp]
    calc
      _ = exp (-σ/2) * (√q * √d * √(2*c-d)) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity)
        (exp_le_one_iff.mpr (by linarith))
  apply (div_le_iff₀ (by linarith : 0 < q-1)).mpr
  linarith only [h, sq_nonneg (√(q*d) - √(2*c-d)), sq_sqrt qd, sq_sqrt cd]

variable {p : Nat.Primes} {q m c d B : ℝ} {w : PadicAlgCl p.val}

/-- Transfer a benchmark at a lower order M to the actual order m. -/
theorem benchmark {M r σ : ℝ} (hM : 0 < M) (le : M ≤ m)
    (hc : c ≤ M) (hd : d ≤ M-1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (test : M*r ≤ score q σ c d) :
    ∃ x y : ℝ, x ≤ m ∧ y ≤ m-1 ∧ 0 ≤ y ∧ y ≤ x ∧ m*r ≤ score q σ x y := by
  let t := m/M
  have ht : 1 ≤ t := (le_div_iff₀ hM).mpr (by simpa)
  have pos : 0 ≤ t := by linarith
  have eq : t*M = m := div_mul_cancel₀ _ hM.ne'
  refine ⟨t*c,t*d,(mul_le_mul_of_nonneg_left hc pos).trans_eq eq,?_,
    mul_nonneg pos hd0,mul_le_mul_of_nonneg_left hdc pos,?_⟩
  · linarith only [eq,ht,mul_le_mul_of_nonneg_left hd pos]
  · rw [score_scale _ _ _ _ pos]
    exact le_trans (by rw [← mul_assoc,eq]) (mul_le_mul_of_nonneg_left test pos)

theorem active (hp : p.val = 3) (flag : Bool) (hq : 1 < q)
    (hm : 3 ≤ m) (jet : JBound (w - ε flag) m (m-1))
    (hc : c ≤ m) (hd : d ≤ m-1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (test : B ≤ score q (hex.weightLog flag) c d) :
    hex.Local p q w (B - 1/2) := by
  let η := 1/2 + 2*hex.vf p.val flag
  let h := 1-η/(m-1)
  have hw : hex.wild p.val = 1 := by simp [wild, hp, n]
  have hv : hex.vd p.val = 1/2 := by rw [vd, hw]
  have he : 0 ≤ η ∧ η ≤ 3/2 := by
    cases flag <;> norm_num [η,vf,hv]
  have hs : 0 ≤ hex.weightLog flag := by
    cases flag <;> simp only [weightLog] <;>
      exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have pos : 0 < m-1 := by linarith
  have hh : 0 ≤ h := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by linarith))
  have hh' : h ≤ 1 := sub_le_self _ (div_nonneg he.1 pos.le)
  have eq : h * (m-1) = m-η-1 := by
    dsimp only [h]
    rw [sub_mul, div_mul_cancel₀ _ pos.ne']
    ring
  have depth' : hex.depth p.val flag m = m - η := by
    rw [depth,hw,hv]
    dsimp only [η]
    ring
  refine Local.active flag (h*c) (h*d) jet (by rw [hw,hv]; linarith)
    ?_ ?_ (mul_nonneg hh hd0) (mul_le_mul_of_nonneg_left hdc hh) ?_
  · rw [depth']
    linarith only [eq, hh', mul_le_mul_of_nonneg_left hc hh]
  · rw [depth',← eq]
    exact mul_le_mul_of_nonneg_left hd hh
  · rw [score_scale _ _ _ _ hh]
    have fee := mul_le_mul_of_nonneg_left ((score_le hq hs hd0 hdc).trans hd)
      (sub_nonneg.mpr hh')
    have vf' : η = 1/2 + 2*hex.vf p.val flag := rfl
    linarith only [test,fee,eq,vf']

theorem inactive (hp : p.val = 3) (jet : JExact w 1 0) :
    hex.Local p q w (-7/6) := by
  refine Local.inactive (m:=1) (D:=1) (by simpa using jet) (by norm_num) ?_
  norm_num [hp,vd,wild,n]

/-- The variation with m is unrestricted, provided the ordinary score
    is witnessed by an admissible pair at this order. -/
theorem marked (hp : p.val = 3) (flag : Bool) (hq : 1 < q)
    (roots : Fin 4 → PadicAlgCl p.val) (i : Fin 4) (hm : 3 ≤ m)
    (jet : JBound (roots i - ε flag) m (m-1))
    (others : ∀ j, j ≠ i → JExact (roots j) 1 0)
    (hc : c ≤ m) (hd : d ≤ m-1) (hd0 : 0 ≤ d) (hdc : d ≤ c)
    (test : B ≤ score q (hex.weightLog flag) c d) :
    ∃ g : Fin 4 → ℝ, (∀ j, hex.Local p q (roots j) (g j)) ∧
      ∑ j, g j = B - 4 := by
  refine ⟨fun j => (if j=i then B+2/3 else 0) - 7/6, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp only [↓reduceIte, show B+2/3-7/6 = B-1/2 by ring]
      exact active hp flag hq hm jet hc hd hd0 hdc test
    · simp only [h, ↓reduceIte,zero_sub,← neg_div]
      exact inactive hp (others j h)
  · rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq' i (fun _ => B+2/3)]
    norm_num [Finset.sum_const]
    ring

theorem unmarked (hp : p.val = 3) (roots : Fin 4 → PadicAlgCl p.val)
    (jet : ∀ j, JExact (roots j) (3/4) 0) :
    ∃ g : Fin 4 → ℝ, (∀ j, hex.Local p q (roots j) (g j)) ∧
      ∑ j, g j = -4 := by
  refine ⟨fun _ => -1, ?_, by norm_num [Finset.sum_const]⟩
  intro j
  refine Local.inactive (m:=3/4) (D:=3/4) (by simpa using jet j) (by norm_num) ?_
  norm_num [hp,vd,wild,n]

end
end Three366

#print axioms Three366.score_le
#print axioms Three366.benchmark
#print axioms Three366.active
#print axioms Three366.inactive
#print axioms Three366.marked
#print axioms Three366.unmarked
