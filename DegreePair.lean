import DegreeMotion

/-! Exact covariance of a finite comparison for all symmetries of
the form x²+xy+y² and scalar cube roots of unity. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {x y v w a b r : E}

def MotionPair (x y v w : E) : Prop :=
  (∀ e : E →ₐ[ℚ] ℂ, Nonreal e x y → Nonreal e v w) ∧
  archMean v w = archMean x y ∧
  ∀ (p : Nat.Primes) (q : PPlace E p.val), Motion p (atPlace p q x) (atPlace p q y)
    (atPlace p q v) (atPlace p q w)

namespace MotionPair
theorem refl (x y : E) : MotionPair x y x y :=
  ⟨fun _ => id,rfl,fun _ _ _ _ _ h => ⟨_,_,_,h,rfl,rfl,rfl,id⟩⟩

theorem trans (h : MotionPair x y v w) (g : MotionPair v w a b) : MotionPair x y a b := by
  refine ⟨fun e => g.1 e ∘ h.1 e,g.2.1.trans h.2.1,?_⟩
  intro p q f s A hh
  obtain ⟨_,_,_,hB,hb,hg,hd,hD⟩ := h.2.2 p q hh
  obtain ⟨_,_,_,hC,hc,hj,hm,hM⟩ := g.2.2 p q hB
  exact ⟨_,_,_,hC,hc.trans hb,hj.trans hg,hm.trans hd,hM ∘ hD⟩

theorem turn (x y : E) : MotionPair x y y (-(x+y)) := by
  refine ⟨?_,?_,?_⟩
  · intro e hn he
    apply hn
    simp only [map_neg,map_add] at he
    linear_combination he
  · unfold archMean
    congr 1
    apply sum_congr rfl
    intro e _
    rw [map_neg,map_add,show e y + -(e x+e y) = -e x by ring,norm_neg,norm_neg]
    congr 3
    ring
  · intro p q
    rw [map_neg,map_add]
    exact Motion.turn _ _ _

theorem flip (x y : E) : MotionPair x y x (-(x+y)) := by
  refine ⟨?_,?_,?_⟩
  · intro e hn he
    apply hn
    simp only [map_neg,map_add] at he
    linear_combination -he
  · unfold archMean
    congr 1
    apply sum_congr rfl
    intro e _
    rw [map_neg,map_add,show e x + -(e x+e y) = -e y by ring,norm_neg,norm_neg]
    congr 3
    ring
  · intro p q
    rw [map_neg,map_add]
    exact Motion.flip _ _ _

theorem scale (x y : E) (hr : r^3=1) : MotionPair x y (r*x) (r*y) := by
  refine ⟨?_,?_,?_⟩
  · intro e hn he
    have hr' : r ≠ 0 := by intro hh; simp [hh] at hr
    have hn' := (map_ne_zero_iff e e.injective).mpr hr'
    have hh := mul_ne_zero hn' ((map_ne_zero_iff (starRingEnd ℂ)
      (starRingEnd ℂ).injective).mpr hn')
    apply hn
    apply mul_left_cancel₀ hh
    simp only [map_mul] at he
    linear_combination he
  · unfold archMean
    congr 1
    apply sum_congr rfl
    intro e _
    have h : ‖e r‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3 ≠ 0)).mp
      rw [← norm_pow,← map_pow,hr,map_one,norm_one,one_pow]
    rw [map_mul,map_mul,← mul_add,norm_mul,norm_mul,norm_mul,h,one_mul,one_mul,one_mul]
  · intro p q
    rw [map_mul,map_mul]
    exact Motion.scale _ _ (by rw [← map_pow,hr,map_one])

theorem transport {e : E →ₐ[ℚ] ℂ} {S : Finset Nat.Primes} {T : Family E}
    (h : MotionPair x y v w) (hn : Nonreal e x y) (ho : Off S x y)
    (ht : admissible S x y T) :
    ∃ U : Family E, Nonreal e v w ∧ Off S v w ∧ admissible S v w U ∧
      gain S U = gain S T ∧ height S v w = height S x y := by
  have H (p : Nat.Primes) (q : PPlace E p.val) : ∃ t : Test p, p ∈ S →
      Fits t (atPlace p q v) (atPlace p q w) ∧ net t = net (T p q) ∧
      logSize p q v w = logSize p q x y := by
    by_cases hp : p ∈ S
    · obtain ⟨t,fit,eq,sz⟩ := Motion.test (h.2.2 p q) (ht p hp q)
      refine ⟨t,fun _ => ⟨fit,eq,?_⟩⟩
      simp only [logSize,← norm_atPlace,sz]
    · exact ⟨T p q,fun H => (hp H).elim⟩
  choose U hU using H
  refine ⟨U,h.1 e hn,fun p hp q => Motion.free (h.2.2 p q) (ho p hp q),
    fun p hp q => (hU p q hp).1,?_,?_⟩
  · unfold gain
    exact sum_congr rfl fun p hp => sum_congr rfl fun q _ =>
      congrArg (_ * ·) (hU p q hp).2.1
  · rw [height,height,h.2.1]
    exact congrArg (_ + ·) (sum_congr rfl fun p hp => sum_congr rfl fun q _ =>
      congrArg (_ * ·) (hU p q hp).2.2)
end MotionPair
end
end Global366
#print axioms Global366.MotionPair.turn
#print axioms Global366.MotionPair.flip
#print axioms Global366.MotionPair.scale
#print axioms Global366.MotionPair.transport
