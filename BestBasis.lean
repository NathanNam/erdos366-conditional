import BasisOrder
import ShiftBasis
import WeightContinuity
import FiniteReduction

/-! For each fitted line, optimize the direct score on a compact interval.
The two zero-weight orders each have only one value per place. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {x y : E} {v : PPlace E p.val} {t u : Test p}

def trial (t : Test p) (w : ℝ) :=
  (direct (prism p) t.s w - w*flagHeight t.f)*Real.log p.val

theorem trial_best (h : Nonrational x y)
    (fit : Fits t (atPlace p v x) (atPlace p v y)) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ z : ℝ, 0 ≤ z → trial t z ≤ trial t w := by
  obtain ⟨c,hc,_⟩ := contact_depth (a:=t.f) h fit (by rw [sameLine,mul_comm])
  have hs := fit.1.choose_spec.2.1
  have hc0 := hc.bound_iff.mp hs
  let L := weightBox (prism p) t.s c
  have hl : 0 ≤ L := weightBox_nonneg _ hc hc0
  have cont : ContinuousOn (trial t) (Set.Icc 0 L) :=
    (((direct_continuous _ _ hs).mono Set.Icc_subset_Ici_self).sub
      (continuousOn_id.mul continuousOn_const)).mul continuousOn_const
  obtain ⟨w,hw,hbest⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hl) cont
  refine ⟨w,hw.1,?_⟩
  intro z hz
  rcases le_total z L with le|ge
  · exact hbest ⟨hz,le⟩
  refine le_trans ?_ (hbest (show (0:ℝ) ∈ Set.Icc 0 L from ⟨le_rfl,hl⟩))
  unfold trial
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  rw [zero_mul,sub_zero]
  exact (sub_le_self _ (mul_nonneg hz (height_flag_pos _).le)).trans
    (largeWeight _ hc hc0 hz ge)

theorem one_line_best (h : Nonrational x y)
    (fit : Fits t (atPlace p v x) (atPlace p v y)) :
    ∃ m : Test p, Fits m (atPlace p v x) (atPlace p v y) ∧
      ∀ u : Test p, Fits u (atPlace p v x) (atPlace p v y) →
        sameLine t.f u.f → u.middle ≠ true → net u ≤ net m := by
  obtain ⟨w,hw,hm⟩ := trial_best h fit
  refine ⟨chooseWeight t w,⟨fit.1,hw,by simp [chooseWeight]⟩,?_⟩
  intro u hu he hn
  rw [net,D,ite_eq_right hn,← basisSameFn (prism p) fit hu he,← same_height he]
  exact hm _ hu.2.1

theorem zero_order_eq {X Y : ℂ_[p]} (ht : Fits t X Y) (hu : Fits u X Y)
    (ht0 : t.w=0) (hu0 : u.w=0) (he : t.middle = u.middle) :
    net t = net u := by
  rw [net,net,D,D,he,ht0,hu0,zero_mul,zero_mul,basisDirect (prism p) ht hu,
    basisBack (prism p) ht hu]

theorem zero_order_best (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val) :
    ∃ m : Test p, Fits m (atPlace p v x) (atPlace p v y) ∧
      ∀ u : Test p, Fits u (atPlace p v x) (atPlace p v y) → u.w=0 → net u ≤ net m := by
  obtain ⟨t,ht,_⟩ := fitted_zero h p v
  let f := chooseWeight t 0
  have hf : Fits f (atPlace p v x) (atPlace p v y) := ⟨ht.1,le_rfl,by simp [f,chooseWeight]⟩
  have hfront (u : Test p) (hu : Fits u (atPlace p v x) (atPlace p v y)) (hz : u.w=0)
      (hu' : u.middle = false) : net u = net f := zero_order_eq hu hf hz rfl hu'
  by_cases hp : p.val=2 ∨ p.val=3
  · let b : Test p := {f with middle:=true}
    have hb : Fits b (atPlace p v x) (atPlace p v y) :=
      ⟨ht.1,le_rfl,fun _ => ⟨rfl,hp⟩⟩
    have best (u : Test p) (hu : Fits u (atPlace p v x) (atPlace p v y)) (hz : u.w=0) :
        net u ≤ max (net f) (net b) := by
      cases he : u.middle
      · exact (hfront u hu hz he).le.trans (le_max_left _ _)
      · exact (zero_order_eq hu hb hz rfl he).le.trans (le_max_right _ _)
    rcases max_choice (net f) (net b) with he|he
    · exact ⟨_,hf,fun u hu hz => (best u hu hz).trans he.le⟩
    · exact ⟨_,hb,fun u hu hz => (best u hu hz).trans he.le⟩
  refine ⟨_,hf,fun u hu hz => (hfront u hu hz ?_).le⟩
  cases he : u.middle
  · rfl
  · exact (hp (hu.2.2 he).2).elim

end
end Global366
#print axioms Global366.trial_best
#print axioms Global366.one_line_best
#print axioms Global366.zero_order_best
