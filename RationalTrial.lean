import DirectComparison

/-! Approximation from below preserves the permitted interval.
The trial on a positive weight remains positive, and zero stays zero. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem rationalTrial {p : Nat.Primes} {X Y : ℂ_[p]} {t : Test p} {ε : ℝ}
    (hf : Fits t X Y) (hp : permitted t) (hm : t.middle = false) (he : 0 < ε) :
    ∃ u : Test p, Fits u X Y ∧ permitted u ∧ u.middle = false ∧
      (∃ q : ℚ, u.w = (q:ℝ)) ∧ u.w ≤ t.w ∧ net t - ε < net u ∧
      u.f = t.f ∧ u.s = t.s ∧ (t.w = 0 → u.w = 0) := by
  by_cases hz : t.w = 0
  · exact ⟨t,hf,hp,hm,⟨0,by simpa using hz⟩,le_rfl,sub_lt_self _ he,rfl,rfl,id⟩
  have ht : 0 < t.w := lt_of_le_of_ne hf.2.1 (Ne.symm hz)
  have cont : ContinuousOn (trial t) (Set.Ici 0) :=
    ((direct_continuous _ _ hf.1.choose_spec.2.1).sub
      (continuousOn_id.mul continuousOn_const)).mul continuousOn_const
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (cont t.w ht.le) ε he
  obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (max_lt ht (sub_lt_self _ hδ))
  obtain ⟨hq0,hclose⟩ := max_lt_iff.mp hq
  have hd : dist (q:ℝ) t.w < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hqt)]
    linarith only [hclose]
  have htrial := hnear hq0.le hd
  rw [Real.dist_eq,abs_lt] at htrial
  refine ⟨chooseWeight t q,⟨hf.1,hq0.le,by simp [chooseWeight]⟩,?_,rfl,⟨q,rfl⟩,
    hqt.le,?_,rfl,rfl,fun eq => (hz eq).elim⟩
  · obtain ⟨hshort,c,hc,hcap⟩ := hp.resolve_left hz
    refine Or.inr ⟨hshort,c,hc,?_⟩
    by_cases hl : 5 ≤ p.val <;> simp only [hl,↓reduceIte] at hcap ⊢ <;> exact hqt.le.trans hcap
  · rw [net,fitted_direct hf]
    change trial t t.w - ε < trial t q
    linarith only [htrial.1]

end
end Global366
#print axioms Global366.rationalTrial
