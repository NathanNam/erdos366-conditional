import OtherOrder
import MinRead

/-! Finitely generated kernels give actual minima of all the unshifted
    words. The positive coefficients of the bands allow independent
    choices of all the minimizing columns. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])

theorem single_min (j : ℕ) {H : Col F → Prop} (h : Good F H)
    {r : ℝ} (hr : Single F j s H r) :
    ∃ u, IsLeast {x | Single F j s H x} u := by
  obtain ⟨X,hX,hmax⟩ := (bestRead F s 1 j h).2.2.1
  obtain ⟨Y,hY,hv⟩ := hr
  have hn : first F j 1 s X ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr hv.ne) (hmax Y hY))
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) hn
  refine ⟨u,⟨X,hX,hu⟩,?_⟩
  rintro a ⟨Z,hZ,hz⟩
  exact hz.bound_iff.mp (hu.bound.of_norm_le (hmax Z hZ))

theorem double_min (j : ℕ) {H : Col F → Prop} (h : Good F H)
    {r : ℝ} (hr : Double F j s H r) :
    ∃ u, IsLeast {x | Double F j s H x} u := by
  obtain ⟨⟨X,hX,hfst⟩,Y,hY,h0,hsnd⟩ := (bestRead F s 1 j h).2.2
  have hmax (Z T : Col F) (hZ : H Z) (hT : H T) (hk : first F j 1 s T = 0) :
      ‖first F j 1 s Z * second F j 1 s T‖ ≤ ‖first F j 1 s X * second F j 1 s Y‖ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (hfst Z hZ) (hsnd T hT hk) (norm_nonneg _) (norm_nonneg _)
  obtain ⟨Z,T,hZ,hT,hk,hv⟩ := hr
  have hn : first F j 1 s X * second F j 1 s Y ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (norm_pos_iff.mpr hv.ne) (hmax Z T hZ hT hk))
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) hn
  refine ⟨u,⟨X,Y,hX,hY,h0,hu⟩,?_⟩
  rintro a ⟨W,V,hW,hV,hq,hz⟩
  exact hz.bound_iff.mp (hu.bound.of_norm_le (hmax W V hW hV hq))

theorem good_K (j : ℕ) : Good F (K F j s) := by
  simpa only [true_and] using! (bestRead F s 1 j (good_all F)).2.1

/-- The same minimizing slots work in all five words. -/
theorem word_minima :
    ∃ a b c d e, IsLeast {x | A2 F s x} a ∧ IsLeast {x | A21 F s x} b ∧
      IsLeast {x | A12 F s x} c ∧ IsLeast {x | A22 F s x} d ∧
      IsLeast {x | A121 F s x} e := by
  obtain ⟨_,_,_,_,_,h2,⟨_,_,_,h21,_⟩,⟨_,_,h1,h12,_⟩,⟨_,_,_,h22,_⟩,⟨_,_,_,_,_,h121,_⟩⟩ :=
    words_witness F s
  have g0 := good_K F s 0
  have g1 := good_K F s 1
  have g10 := (bestRead F s 1 0 g1).1
  obtain ⟨u,hu⟩ := double_min F s 0 (good_all F) h2
  obtain ⟨v,hv⟩ := double_min F s 1 (good_all F) h1
  obtain ⟨x,hx⟩ := single_min F s 1 g0 h21
  obtain ⟨y,hy⟩ := single_min F s 0 g1 h12
  obtain ⟨z,hz⟩ := double_min F s 1 g0 h22
  obtain ⟨w,hw⟩ := single_min F s 2 g10 h121
  refine ⟨u,u+x/p.val,v/p.val+y,u+z/p.val,v/p.val+y+w/(p.val:ℝ)^2,
    hu,⟨⟨_,_,hu.1,hx.1,rfl⟩,?_⟩,⟨⟨_,_,hv.1,hy.1,rfl⟩,?_⟩,
    ⟨⟨_,_,hu.1,hz.1,rfl⟩,?_⟩,⟨⟨_,_,_,hv.1,hy.1,hw.1,rfl⟩,?_⟩⟩
  · rintro _ ⟨_,_,ha,hb,rfl⟩
    exact add_le_add (hu.2 ha) (div_le_div_of_nonneg_right (hx.2 hb) (by positivity))
  · rintro _ ⟨_,_,ha,hb,rfl⟩
    exact add_le_add (div_le_div_of_nonneg_right (hv.2 ha) (by positivity)) (hy.2 hb)
  · rintro _ ⟨_,_,ha,hb,rfl⟩
    exact add_le_add (hu.2 ha) (div_le_div_of_nonneg_right (hz.2 hb) (by positivity))
  · rintro _ ⟨_,_,_,ha,hb,hc,rfl⟩
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right (hv.2 ha) (by positivity))
      (hy.2 hb)) (div_le_div_of_nonneg_right (hw.2 hc) (by positivity))

theorem back_exists_least : ∃ r, IsLeast (backSet F s) r := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he⟩ := word_minima F s
  unfold backSet
  split
  · refine ⟨_,⟨d,b,e,hd.1,hb.1,he.1,rfl⟩,?_⟩
    rintro _ ⟨_,_,_,hu,hv,hw,rfl⟩
    linarith only [hd.2 hu,hb.2 hv,he.2 hw]
  · refine ⟨_,⟨a,b,c,ha.1,hb.1,hc.1,rfl⟩,?_⟩
    rintro _ ⟨_,_,_,hu,hv,hw,rfl⟩
    linarith only [ha.2 hu,hb.2 hv,hc.2 hw]

theorem backMin (hs : VBound p.val s 0) : IsLeast (backSet F s) (back F s) := by
  obtain ⟨r,hr⟩ := back_exists_least F s
  rwa [(back_spec F s hs).unique hr.isGLB]

end
end Global366
#print axioms Global366.single_min
#print axioms Global366.double_min
#print axioms Global366.good_K
#print axioms Global366.word_minima
#print axioms Global366.back_exists_least
#print axioms Global366.backMin
