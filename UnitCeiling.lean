import ColumnBound

/-! Above three, each cell is a single isolated slot. The attained
isolated formulas give the exact integral. Both formulas decrease
after the depth of the slope, so larger weights can be truncated. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {c d w v : ℝ}

theorem largeExact (hp : 5 ≤ p.val) (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hw : 0 ≤ w) (hd : VBound p.val (F.D s) d)
    (he : d = c ∨ VExact p.val (F.D s) d) :
    direct F s w = bands (G c) (H c d) w := by
  have hi := usual F hc hs.bound hd
  have h0 := hs.bound.mono hc
  have trial {U : F.A} {x : ℝ} (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) :
      J1 F s U (G c x) ∧ J2 F s U (H c d x) := by
    obtain ⟨X,Y,z,y,hX,hY,hy,hg,hh⟩ := (sharp F 0 ht hu hc hs hd he).1
    exact ⟨⟨X,z,trivial,hX,hg⟩,⟨X,Y,z,y,trivial,trivial,hX,hY,hy,hh⟩⟩
  refine le_antisymm ?_ (direct_large F (by omega) (cells F s h0) hw hi)
  have single {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
      cell F (J1 F s) w l u ≤ ∫ r in l..u, G c (w/r) := by
    have b := cell_upper F s (J1 F s) h0 (by simp) (fun r => G c (w/r)) 0 hl hlu hw
      (hi.1.comp_continuousOn (continuousRatio w hl (hl.trans hlu)))
      (fun _ _ _ ht hu => by rw [add_zero]; exact (trial ht hu).1)
    simpa only [mul_zero,add_zero] using b
  have double {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
      cell F (J2 F s) w l u ≤ ∫ r in l..u, H c d (w/r) := by
    have b := cell_upper F s (J2 F s) h0 (by simp) (fun r => H c d (w/r)) 0 hl hlu hw
      (hi.2.1.comp_continuousOn (continuousRatio w hl (hl.trans hlu)))
      (fun _ _ _ ht hu => by rw [add_zero]; exact (trial ht hu).2)
    simpa only [mul_zero,add_zero] using b
  rw [direct,ite_eq_right (show p.val ≠ 2 by omega),ite_eq_right (show p.val ≠ 3 by omega)]
  unfold bands
  exact add_le_add (add_le_add (single (by norm_num) (by norm_num))
    (double (by norm_num) (by norm_num))) (single (by norm_num) (by norm_num))

private theorem band_decreasing {l u : ℝ} (f : ℝ → ℝ) (hf : Continuous f)
    (hm : ∀ x y : ℝ, c ≤ x → x ≤ y → f y ≤ f x)
    (hc : 0 ≤ c) (hv : c ≤ v) (hw : v ≤ w)
    (hl : 0 < l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ r in l..u, f (w/r)) ≤ ∫ r in l..u, f (v/r) := by
  apply integral_mono_on hlu
    (hf.comp_continuousOn (continuousRatio w hl (hl.trans_le hlu))).intervalIntegrable
    (hf.comp_continuousOn (continuousRatio v hl (hl.trans_le hlu))).intervalIntegrable
  intro r hr
  have hpos := hl.trans_le hr.1
  refine hm _ _ ((le_div_iff₀ hpos).mpr ?_) (div_le_div_of_nonneg_right hw hpos.le)
  exact (mul_le_of_le_one_right hc (hr.2.trans hu)).trans hv

theorem largeAntitone (hp : 5 ≤ p.val) (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hv : c ≤ v) (hw : v ≤ w) : direct F s w ≤ direct F s v := by
  obtain ⟨d,hd,he⟩ : ∃ d, VBound p.val (F.D s) d ∧ (d = c ∨ VExact p.val (F.D s) d) := by
    by_cases h : F.D s = 0
    · exact ⟨c,by rw [h]; exact VBound.zero,Or.inl rfl⟩
    obtain ⟨d,hd⟩ := VExact.exists (p:=p.val) h
    exact ⟨d,hd.bound,Or.inr hd⟩
  rw [largeExact F hp hc hs (hc.trans (hv.trans hw)) hd he,
    largeExact F hp hc hs (hc.trans hv) hd he]
  have hi := usual F hc hs.bound hd
  have hg : ∀ x y : ℝ, c ≤ x → x ≤ y → G c y ≤ G c x := by
    intro x y hx hy
    unfold G
    exact (min_le_right ..).trans (le_min (by linarith) (by linarith))
  have hh : ∀ x y : ℝ, c ≤ x → x ≤ y → H c d y ≤ H c d x := by
    intro x y hx hy
    unfold H
    exact (min_le_right ..).trans (le_min ((min_le_right ..).trans (by linarith))
      (min_le_min le_rfl (by linarith)))
  unfold bands
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact band_decreasing _ hi.1 hg hc hv hw (by norm_num) (by norm_num) (by norm_num)
  · exact band_decreasing _ hi.2.1 hh hc hv hw (by norm_num) (by norm_num) (by norm_num)
  · exact band_decreasing _ hi.1 hg hc hv hw (by norm_num) (by norm_num) (by norm_num)

theorem depthSlope (hp : 5 ≤ p.val) (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hw : c ≤ w) : direct F s w ≤ direct F s c :=
  largeAntitone F hp hc hs le_rfl hw

theorem unitSlope (hp : 5 ≤ p.val) (hs : VExact p.val s 0)
    (hw : 0 ≤ w) : direct F s w ≤ direct F s 0 :=
  depthSlope F hp le_rfl hs hw

end
end Global366
#print axioms Global366.largeExact
#print axioms Global366.largeAntitone
#print axioms Global366.depthSlope
#print axioms Global366.unitSlope
