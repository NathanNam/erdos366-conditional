import GridSlope

/-! Replace the arbitrary nonnegative weights by downward rounding on
    a fixed mesh. The cost decreases, and only one error term per prime
    is needed because the place weights above each prime sum to one. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable {x y : E} {S : Finset Nat.Primes} {T : Family E}


/-- The smallest possible flag fee is log(4/3)/4. -/
theorem grid_fee (f : Flag) : Real.log (4/3)/4 ≤ flagHeight f := by
  have h0 : (1:ℝ) ≤ f.form := by exact_mod_cast f.form_pos
  rw [flagHeight,f.height]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by norm_num) (by nlinarith)) (by norm_num)

def gridRate := Real.log 15/2 - Real.log (4/3)/4

theorem gridRate_le : gridRate ≤ 1.283 := by
  have h := Spectral93.log_1.1
  rw [one_div,Real.log_inv] at h
  rw [gridRate,Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
  linarith only [h,Real.log_two_gt_d9,Spectral93.log_three.2]

theorem gridRate_nonneg : 0 ≤ gridRate := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 4/3) (show (4:ℝ)/3 ≤ 15 by norm_num)
  unfold gridRate
  linarith only [h,Real.log_nonneg (show (1:ℝ) ≤ 15 by norm_num)]

theorem grid_trial_log {X Y : ℂ_[p]} {t : Test p} (hf : Fits t X Y) (hp : permitted t)
    (N : ℕ) (hN : 0 < N) :
    ∃ u : Test p, Fits u X Y ∧ permitted u ∧ u.middle = false ∧
      (∃ k : ℕ, u.w = (k:ℝ)/N) ∧ u.w ≤ t.w ∧
      net t ≤ net u + (gridRate/(N:ℝ)) * Real.log p.val := by
  obtain ⟨k,hk,hd⟩ := floor_step hf.2.1 N hN
  let w := (k:ℝ)/N
  have hw : 0 ≤ w := by unfold w; positivity
  have hu : Fits (chooseWeight t w) X Y := ⟨hf.1,hw,by simp [chooseWeight]⟩
  refine ⟨chooseWeight t w,hu,?_,rfl,⟨k,rfl⟩,hk,?_⟩
  · rcases hp with h|⟨hs,c,hc,hcap⟩
    · exact Or.inl (le_antisymm (hk.trans h.le) hw)
    · refine Or.inr ⟨hs,c,hc,?_⟩
      by_cases hl : 5 ≤ p.val <;> simp only [hl,↓reduceIte] at hcap ⊢ <;> exact hk.trans hcap
  · rw [net,net,fitted_direct hf,fitted_direct hu,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    change direct (prism p) t.s t.w - t.w * flagHeight t.f ≤
      direct (prism p) t.s w - w * flagHeight t.f + gridRate/(N:ℝ)
    have hv := gridSlope (prism p) hf.1.choose_spec.2.1 hf.2.1 hw
    have hw' : 0 ≤ t.w-w := sub_nonneg.mpr hk
    change |t.w-w| ≤ 1/(N:ℝ) at hd
    rw [abs_of_nonneg hw'] at hd
    rw [abs_of_nonneg hw',Bsource_eq] at hv
    have hj := mul_le_mul_of_nonneg_left (grid_fee t.f) hw'
    have hv' := mul_le_mul_of_nonneg_right hd gridRate_nonneg
    rw [div_mul_eq_mul_div,one_mul] at hv'
    unfold gridRate at hv' ⊢
    linarith only [hv,hj,hv']

theorem grid_approx_fee (h : Nonrational x y) (ht : admissible S x y T)
    (N : ℕ) (hN : 0 < N) :
    ∃ U : Family E, (∀ p ∈ S, ∀ v, Fits (U p v) (atPlace p v x) (atPlace p v y) ∧
        permitted (U p v) ∧ (U p v).middle=false ∧ ∃ k : ℕ, (U p v).w = (k:ℝ)/N) ∧
      gain S T ≤ gain S U + (gridRate/(N:ℝ)) * ∑ p ∈ S, Real.log p.val := by
  have aux (p : Nat.Primes) (v : PPlace E p.val) :
      ∃ u : Test p, p ∈ S → Fits u (atPlace p v x) (atPlace p v y) ∧
      permitted u ∧ u.middle=false ∧ (∃ k : ℕ, u.w = (k:ℝ)/N) ∧
      net (T p v) ≤ net u + (gridRate/(N:ℝ))*Real.log p.val := by
    by_cases hp : p ∈ S
    · obtain ⟨t,hf,ha,hb,_⟩ := improve h (ht p hp v)
      obtain ⟨u,hu,hp',hm,hk,_,he⟩ := grid_trial_log hf ha N hN
      exact ⟨u,fun _ => ⟨hu,hp',hm,hk,hb.trans he⟩⟩
    · exact ⟨T p v,fun he => (hp he).elim⟩
  choose U hU using aux
  refine ⟨U,?_,?_⟩
  · intro p hp v
    obtain ⟨hf,hp',hm,hk,_⟩ := hU p v hp
    exact ⟨hf,hp',hm,hk⟩
  · rw [gain,gain,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro p hp
    calc
      _ ≤ ∑ v : PPlace E p.val, v.place.weight * (net (U p v) + gridRate/(N:ℝ)*Real.log p.val) :=
        sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hU p v hp).2.2.2.2
          (Place.weight_pos v.place).le
      _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul,sum_weights,one_mul]

theorem grid_approx_log (h : Nonrational x y) (ht : admissible S x y T)
    (N : ℕ) (hN : 0 < N) :
    ∃ U : Family E, (∀ p ∈ S, ∀ v, Fits (U p v) (atPlace p v x) (atPlace p v y) ∧
        permitted (U p v) ∧ (U p v).middle=false ∧ ∃ k : ℕ, (U p v).w = (k:ℝ)/N) ∧
      gain S T ≤ gain S U + (Real.log 15/2/(N:ℝ)) * ∑ p ∈ S, Real.log p.val := by
  obtain ⟨U,hu,hg⟩ := grid_approx_fee h ht N hN
  refine ⟨U,hu,le_trans hg (add_le_add_right ?_ _)⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))) (by positivity))
    (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)

theorem grid_approx_numeric (h : Nonrational x y) (ht : admissible S x y T)
    (N : ℕ) (hN : 0 < N) :
    ∃ U : Family E, (∀ p ∈ S, ∀ v, Fits (U p v) (atPlace p v x) (atPlace p v y) ∧
        permitted (U p v) ∧ (U p v).middle=false ∧ ∃ k : ℕ, (U p v).w = (k:ℝ)/N) ∧
      gain S T ≤ gain S U + (1.36/(N:ℝ)) * ∑ p ∈ S, Real.log p.val := by
  obtain ⟨U,hu,hg⟩ := grid_approx_fee h ht N hN
  refine ⟨U,hu,le_trans hg (add_le_add_right ?_ _)⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (gridRate_le.trans (by norm_num)) (by positivity))
    (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)

end
end Global366
#print axioms Global366.grid_trial_log
#print axioms Global366.grid_approx_fee
#print axioms Global366.grid_approx_log
#print axioms Global366.grid_approx_numeric
