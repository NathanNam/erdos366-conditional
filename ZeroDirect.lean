import Bands
import LiftShift93

/-! Upper certificates for the isolated alternative of a local test.
    Sharp columns give simultaneous upper bounds at realizable shifts.
    Exact depths of an arbitrary shift are unnecessary. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {c d w t f : ℝ} {g h : ℝ → ℝ}

/-- Every isolated test lies under the attained lower functions. -/
theorem isolated_ceiling (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hd : VExact p.val (F.D s) d) (hi : Isolated F s g h) :
    ∀ x : ℝ, 0 ≤ x → g x ≤ G c x ∧ h x ≤ H c d x := by
  have atShift (x : ℝ) (_ : 0 ≤ x) (hr : LiftShift93.Realizable F 0 x) :
      g x ≤ G c x ∧ h x ≤ H c d x := by
    obtain ⟨U,ht,hu⟩ := hr
    obtain ⟨X,Y,u,v,hX,hY,hv,hu',hprod⟩ := (sharp F 0 ht hu hc hs hd.bound (.inr hd)).1
    have htest := hi.2.2 0 x U ht hu X u hX
    exact ⟨hu'.bound_iff.mp htest.1,hprod.bound_iff.mp (htest.2 Y v hY hv)⟩
  intro x hx
  refine ⟨LiftShift93.extend F 0 (f:=G c) (by unfold G;fun_prop) hi.1.continuousOn
    (fun y hy hr => (atShift y hy hr).1) hx,?_⟩
  exact LiftShift93.extend F 0 (f:=H c d) (by unfold H;fun_prop) hi.2.1.continuousOn
    (fun y hy hr => (atShift y hy hr).2) hx

private theorem band_ceiling {a b u : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : Continuous g) (hub : ∀ r ∈ Set.Icc a b, g (w/r) ≤ u) :
    (∫ r in a..b, g (w/r)) ≤ (b-a)*u := by
  have hm : (∫ r in a..b, g (w/r)) ≤ (∫ _ in a..b, u) := intervalIntegral.integral_mono_on hab
    (hg.comp_continuousOn (continuousRatio w ha (ha.trans_le hab))).intervalIntegrable
    (intervalIntegrable_const (c:=u)) hub
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hm

/-- The lengths of the outside bands are in ratio 1:3. Bounding g from
    the right on the first and the left on the last cancels the shifts. -/
theorem isolated_total_ceiling (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hd : VExact p.val (F.D s) d) (hi : Isolated F s g h)
    (hw : 0 ≤ w) (hf : 1 ≤ f) :
    total g h w f ≤ c/10 + 4*d/5 := by
  have hlim := isolated_ceiling F hc hs hd hi
  have h1 := band_ceiling (w:=w) (u:=c-15*w/8) (a:=1/5) (b:=4/15)
    (by norm_num) (by norm_num) hi.1 (by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
      refine (hlim _ (div_nonneg hw hr0.le)).1.trans ((min_le_right _ _).trans ?_)
      linarith only [div_le_div_of_nonneg_left hw hr0 hr.2])
  have h2 := band_ceiling (w:=w) (u:=d) (a:=4/15) (b:=4/5)
    (by norm_num) (by norm_num) hi.2.1 (by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
      exact (hlim _ (div_nonneg hw hr0.le)).2.trans
        ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := band_ceiling (w:=w) (u:=5*w/8) (a:=4/5) (b:=1)
    (by norm_num) (by norm_num) hi.1 (by
      intro r hr
      have hr0 : (0:ℝ) < 4/5 := by norm_num
      refine (hlim _ (div_nonneg hw (hr0.le.trans hr.1))).1.trans
        ((min_le_left _ _).trans ?_)
      linarith only [div_le_div_of_nonneg_left hw hr0 hr.1])
  unfold total
  linarith only [h1,h2,h3,mul_nonneg hw (Real.log_nonneg hf)]

theorem zero_direct (hc : 0 ≤ c) (hhalf : c ≤ 1/2)
    (hs : VExact p.val s c) (hd : VExact p.val (F.D s) (-1/2))
    (hi : Isolated F s g h) (hw : 0 ≤ w) (hf : 1 ≤ f) :
    total g h w f ≤ -7/20 := by
  linarith only [hhalf,isolated_total_ceiling F hc hs hd hi hw hf]

theorem zero_direct_bonus (hp : p.val = 3) (hc : 0 ≤ c) (hhalf : c ≤ 1/2)
    (hs : VExact p.val s c) (hd : VExact p.val (F.D s) (-1/2))
    (hi : Isolated F s g h) (he : Extra F s g h w t) (hw : 0 ≤ w) (hf : 1 ≤ f) :
    total g h w f + 3/8*t ≤ -7/20 := by
  rcases he with rfl|⟨h2,_⟩
  · simpa only [mul_zero,add_zero] using zero_direct F hc hhalf hs hd hi hw hf
  · omega

end
end Global366
#print axioms Global366.isolated_ceiling
#print axioms Global366.isolated_total_ceiling
#print axioms Global366.zero_direct
#print axioms Global366.zero_direct_bonus
