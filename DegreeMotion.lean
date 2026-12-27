import DirectComparison
import ShiftBasis

/-! Hexagonal rotations and reflections transport all the local tests.
For a reflection the second row changes sign to keep determinant one.
Negating the chart then leaves all six direct reading sets unchanged. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} {x y v w r : ℂ_[p]}

private def negMap (F : Fontaine p) (s : ℂ_[p]) : LineMap F s (-s) := by
  refine ⟨fun _ X => (X.1,-X.2), 1, VExact.one, ?_⟩
  intro U j X
  simp [value]

theorem direct_neg_chart (F : Fontaine p) (s : ℂ_[p]) :
    direct F (-s) = direct F s := by
  obtain ⟨a,b,c,d,e,f⟩ := (negMap F s).words
  have h := (negMap F (-s)).words
  rw [neg_neg] at h
  obtain ⟨a',b',c',d',e',f'⟩ := h
  funext t
  unfold direct
  rw [le_antisymm a a',le_antisymm b b',le_antisymm c c',
    le_antisymm d d',le_antisymm e e',le_antisymm f f']

def Motion (p : Nat.Primes) (x y v w : ℂ_[p]) : Prop :=
  ∀ {f s A}, Chart p x y f s A →
    ∃ g t B, Chart p v w g t B ∧ ‖B‖=‖A‖ ∧ flagHeight g = flagHeight f ∧
      direct (prism p) t = direct (prism p) s ∧
      (VBound p.val ((prism p).D s) 0 → VBound p.val ((prism p).D t) 0)

theorem Motion.turn (p : Nat.Primes) (x y : ℂ_[p]) : Motion p x y y (-(x+y)) := by
  intro f s A h
  let g : Flag := ⟨f.j,-(f.i+f.j),f.l,-(f.k+f.l),by linear_combination f.det⟩
  refine ⟨g,s,A,⟨h.1,h.2.1,h.2.2.2,?_⟩,rfl,?_,rfl,id⟩
  · rw [← h.2.2.1,← h.2.2.2]
    simp only [g,Int.cast_neg,Int.cast_add]
    ring
  · simp only [flagHeight,Flag.normSq,g,Int.cast_neg,Int.cast_add]
    congr 2
    ring

theorem Motion.flip (p : Nat.Primes) (x y : ℂ_[p]) : Motion p x y x (-(x+y)) := by
  intro f s A h
  let g : Flag := ⟨f.i,-(f.i+f.j),-f.k,f.k+f.l,by linear_combination f.det⟩
  refine ⟨g,-s,A,⟨h.1,h.2.1.neg,?_,?_⟩,rfl,?_,direct_neg_chart _ _,?_⟩
  · simp [g,h.2.2.1]
  · rw [← h.2.2.1,← h.2.2.2]
    simp only [g,Int.cast_neg,Int.cast_add]
    ring
  · simp only [flagHeight,Flag.normSq,g,Int.cast_neg,Int.cast_add]
    congr 2
    ring
  · intro hd
    have hi : Integral (prism p) s := ⟨h.2.1,hd⟩
    simpa using ((integralInt (prism p) 0).sub hi).2

theorem Motion.scale (x y : ℂ_[p]) (hr : r^3=1) : Motion p x y (r*x) (r*y) := by
  have hu : VExact p.val r 0 := cubeUnit hr (by norm_num)
  intro f s A h
  refine ⟨f,s,r*A,⟨mul_ne_zero hu.ne h.1,h.2.1,by rw [mul_assoc,h.2.2.1],
    by rw [mul_assoc,h.2.2.2]⟩,?_,rfl,rfl,id⟩
  rw [norm_mul,hu,neg_zero,Real.rpow_zero,one_mul]

theorem Motion.free (h : Motion p x y v w) (hf : Free p x y) : Free p v w := by
  obtain ⟨_,_,_,hc,he,hd⟩ := hf
  obtain ⟨g,t,B,hB,hb,_,_,hD⟩ := h hc
  exact ⟨g,t,B,hB,hb.trans he,hD hd⟩

theorem Motion.test (h : Motion p x y v w) {t : Test p} (ht : Fits t x y) :
    ∃ u : Test p, Fits u v w ∧ net u = net t ∧ max ‖v‖ ‖w‖ = max ‖x‖ ‖y‖ := by
  obtain ⟨A,hA⟩ := ht.1
  obtain ⟨g,s,B,hB,hb,hg,hd,_⟩ := h hA
  let u : Test p := ⟨g,s,t.w,false⟩
  have hu : Fits u v w := ⟨⟨B,hB⟩,ht.2.1,by simp [u]⟩
  refine ⟨u,hu,?_,by rw [chart_content hA,chart_content hB,hb]⟩
  rw [net,net,fitted_direct ht,fitted_direct hu]
  simp only [u,hg,hd]

end
end Global366
#print axioms Global366.direct_neg_chart
#print axioms Global366.Motion.turn
#print axioms Global366.Motion.flip
#print axioms Global366.Motion.scale
#print axioms Global366.Motion.test
