import Swap

/-! At weight zero the slot with one reading can be moved through both
readings of the adjacent doubled slot. The final kernel is unchanged.
This identifies the two orders on each cell and hence their integrals. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])


private theorem shiftOneSingle (j : ℕ) (H : Col F → Prop) (a : ℝ) :
    JSingle F s 1 j H a ↔ Single F j s H a := by
  simp [JSingle, Represents, Single, first]

private theorem shiftOneDouble (j : ℕ) (H : Col F → Prop) (a : ℝ) :
    JDouble F s 1 j H a ↔ Double F j s H a := by
  simp [JDouble, Represents, Double, first, second]

private theorem shiftOneK₁ (j : ℕ) : K1 F s 1 j = (fun X => first F j 1 s X = 0) := by
  funext X
  simp [K1]

private theorem shiftOneK₂ (j : ℕ) : K2 F s 1 j = K F j s := by
  funext X
  simp [K2,K1,K]

private theorem slotAdd (j : ℕ) (X Y : Col F) :
    value F j 1 s (X+Y) = value F j 1 s X + value F j 1 s Y := by
  simp only [value,Prod.fst_add,Prod.snd_add,mul_add,map_add]
  ring

private theorem slotSmul (j : ℕ) (c : F.A) (X : Col F) :
    value F j 1 s (c • X) = F.dual (F.frob j c) * value F j 1 s X := by
  change value F j 1 s (c * X.1,c * X.2) = _
  simp only [value,map_mul]
  ring

private theorem slotFirst (j : ℕ) (S : Submodule F.A (Col F)) :
    IsRead F S j (first F j 1 s) :=
  ⟨fun X _ Y _ => by rw [first,slotAdd,fst_add]; rfl,
   fun c X _ => by rw [first,slotSmul,fst_mul,F.fst_dual]; rfl⟩

private theorem slotSecond (j : ℕ) (S : Submodule F.A (Col F))
    (hk : ∀ X ∈ S, first F j 1 s X = 0) : IsRead F S j (second F j 1 s) := by
  refine ⟨fun X _ Y _ => by simp only [second,slotAdd,snd_add,neg_add],?_⟩
  intro c X hx
  have hz : fst (value F j 1 s X) = 0 := hk X hx
  simp only [second,slotSmul,DualNumber.snd_mul,hz,mul_zero,add_zero,F.fst_dual,
    Fontaine.atShift_apply,mul_neg]

variable {H : Col F → Prop} {j : ℕ} {z a b : ℝ}

private theorem firstMinimum (hg : Good F H) (hz : Single F j s H z) :
    ∃ a, ReadMin F H (first F j 1 s) a := by
  obtain ⟨X,hX,hmax⟩ := (bestRead F s 1 j hg).2.2.1
  obtain ⟨Y,hY,hv⟩ := hz
  have hn := norm_pos_iff.mp ((norm_pos_iff.mpr hv.ne).trans_le (hmax Y hY))
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) hn
  exact ⟨u,⟨X,hX,hu⟩,fun Z hZ => hu.bound.of_norm_le (hmax Z hZ)⟩

private theorem splitMinimum (hg : Good F H) (hz : Double F j s H z) :
    ∃ a b, ReadMin F H (first F j 1 s) a ∧
      ReadMin F (fun X => H X ∧ first F j 1 s X = 0) (second F j 1 s) b := by
  obtain ⟨X,Y,hX,hY,hk,hv⟩ := hz
  obtain ⟨v,hv₁⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hv.ne)
  obtain ⟨a,ha⟩ := firstMinimum F s hg (j:=j) (z:=v) ⟨X,hX,hv₁⟩
  obtain ⟨Z,hZ,hZ',hmax⟩ := (bestRead F s 1 j hg).2.2.2
  have hn := norm_pos_iff.mp
    ((norm_pos_iff.mpr (right_ne_zero_of_mul hv.ne)).trans_le (hmax Y hY hk))
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) hn
  exact ⟨a,b,ha,⟨Z,⟨hZ,hZ'⟩,hb⟩,fun T hT => hb.bound.of_norm_le (hmax T hT.1 hT.2)⟩

private theorem minSingle (ha : ReadMin F H (first F j 1 s) a) :
    IsLeast {z | Single F j s H z} a := by
  refine ⟨ha.1,?_⟩
  rintro _ ⟨X,hX,hz⟩
  exact hz.bound_iff.mp (ha.2 X hX)

private theorem minDouble (ha : ReadMin F H (first F j 1 s) a)
    (hb : ReadMin F (fun X => H X ∧ first F j 1 s X = 0) (second F j 1 s) b) :
    IsLeast {z | Double F j s H z} (a+b) := by
  obtain ⟨X,hX,hx⟩ := ha.1
  obtain ⟨Y,⟨hY,hk⟩,hy⟩ := hb.1
  refine ⟨⟨X,Y,hX,hY,hk,hx.mul hy⟩,?_⟩
  rintro _ ⟨U,V,hU,hV,h0,hz⟩
  exact hz.bound_iff.mp ((ha.2 U hU).mul (hb.2 V ⟨hV,h0⟩))

/-- Move the initial reading of slot 0 past the first and then the
second reading of slot 1. The second exchange takes place on the
first kernel of slot 1, where its second reading is semilinear. -/
theorem pairedOrder12 :
    ∃ m, IsLeast {z | J12 F s 1 z} m ∧ IsLeast {z | A12 F s z} m := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,_,hX,hYZ,_⟩,_⟩ := joint_witness F s F.T.one_mem
    (x:=0) (by rw [map_one,zero_div]; exact VExact.one)
  simp only [J1,shiftOneSingle,shiftOneDouble,shiftOneK₁] at hX hYZ
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,hY,hZ,_⟩,_,_⟩ := words_witness F s
  have gX : Good F (fun X => first F 0 1 s X = 0) := by
    simpa only [true_and] using (bestRead F s 1 0 (good_all F)).1
  have gY : Good F (fun X => first F 1 1 s X = 0) := by
    simpa only [true_and] using (bestRead F s 1 1 (good_all F)).1
  obtain ⟨a,ha⟩ := firstMinimum F s (good_all F) hX
  obtain ⟨b,c,hb,hc⟩ := splitMinimum F s (good_all F) hY
  obtain ⟨d,e,hd,he⟩ := splitMinimum F s gX hYZ
  obtain ⟨f,hf⟩ := firstMinimum F s (good_K F s 1) hZ
  obtain ⟨W,hW,hw⟩ := hZ
  obtain ⟨g,hg⟩ := firstMinimum F s gY (j:=0) (z:=_) ⟨W,hW.1,hw⟩
  have e1 : a + d / p.val = b / p.val + g := by
    apply swap F ⊤ _ _ (slotFirst F s 0 _) (slotFirst F s 1 _)
    · simpa only [Submodule.mem_top] using ha
    · simpa only [Submodule.mem_top] using hb
    · simpa only [Submodule.mem_top,true_and] using hg
    · simpa only [Submodule.mem_top,true_and] using hd
  obtain ⟨S,_,hS⟩ := gY
  have e2 : g + e / p.val = c / p.val + f := by
    apply swap F S _ _ (slotFirst F s 0 S) (slotSecond F s 1 S (fun X hx => (hS X).mp hx))
    · simpa only [hS] using hg
    · simpa only [hS,true_and] using hc
    · simpa only [hS] using! hf
    · simpa only [hS,and_comm] using he
  have h1 := minSingle F s ha
  have h2 := minDouble F s hd he
  have h3 := minDouble F s hb hc
  have h4 := minSingle F s hf
  refine ⟨a+(d+e)/p.val,?_,?_⟩
  · simp only [J12,J1,shiftOneSingle,shiftOneDouble,shiftOneK₁]
    refine ⟨⟨_,_,h1.1,h2.1,rfl⟩,?_⟩
    rintro _ ⟨_,_,hu,hv,rfl⟩
    exact add_le_add (h1.2 hu) (div_le_div_of_nonneg_right (h2.2 hv) (by positivity))
  · rw [show a+(d+e)/p.val = (b+c)/p.val + f by
      rw [add_div,add_div b c]; linarith only [e1,e2]]
    refine ⟨⟨_,_,h3.1,h4.1,rfl⟩,?_⟩
    rintro _ ⟨_,_,hu,hv,rfl⟩
    exact add_le_add (div_le_div_of_nonneg_right (h3.2 hu) (by positivity)) (h4.2 hv)

/-- The slot 2 kernel is the intersection of the same three kernels in
either order, so each order can append the same minimizing column. -/
theorem pairedOrder121 :
    ∃ m, IsLeast {z | J121 F s 1 z} m ∧ IsLeast {z | A121 F s z} m := by
  obtain ⟨a,hj,ha⟩ := pairedOrder12 F s
  obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,hw,_⟩⟩ := words_witness F s
  obtain ⟨b,hb⟩ := single_min F s 2 (bestRead F s 1 0 (good_K F s 1)).1 hw
  have eq : (fun X => K1 F s 1 0 X ∧ K2 F s 1 1 X) =
      (fun X => K F 1 s X ∧ first F 0 1 s X = 0) := by
    rw [shiftOneK₁,shiftOneK₂]
    funext X
    exact propext and_comm
  refine ⟨a+b/(p.val:ℝ)^2,?_,?_⟩
  · simp only [J121,eq,shiftOneSingle]
    obtain ⟨u,v,hu,hv,h⟩ := hj.1
    refine ⟨⟨u,v,b,hu,hv,hb.1,by rw [h]⟩,?_⟩
    rintro _ ⟨i,j,k,hi,hj',hk,rfl⟩
    exact add_le_add (hj.2 ⟨i,j,hi,hj',rfl⟩)
      (div_le_div_of_nonneg_right (hb.2 hk) (sq_nonneg _))
  · obtain ⟨u,v,hu,hv,h⟩ := ha.1
    refine ⟨⟨u,v,b,hu,hv,hb.1,by rw [h]⟩,?_⟩
    rintro _ ⟨i,j,k,hi,hj',hk,rfl⟩
    exact add_le_add (ha.2 ⟨i,j,hi,hj',rfl⟩)
      (div_le_div_of_nonneg_right (hb.2 hk) (sq_nonneg _))

private theorem zeroCell (hs : VBound p.val s 0) (J : F.A → ℝ → Prop)
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    (hm : IsLeast {z | J 1 z} z) (ha : 0<a) (hab : a<b) :
    cell F J 0 a b = (b-a)*z := by
  have h := minimum_curve F s hs hj le_rfl ha hab
  have he : cell F J 0 a b = ∫ _ in a..b, z := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab.le]
    intro r hr
    apply IsLeast.unique _ hm
    exact h.2 r hr 1 F.T.one_mem (by rw [map_one,zero_div,zero_div]; exact VExact.one)
  rw [he,intervalIntegral.integral_const,smul_eq_mul]

/-- The two permitted orders give exactly the same integrated score at
zero weight for both exceptional primes. -/
theorem back_eq_direct (hs : VBound p.val s 0) (hp : p.val = 2 ∨ p.val = 3) :
    back F s = direct F s 0 := by
  obtain ⟨a,b,_,d,_,ha,hb,_,hd,_⟩ := word_minima F s
  obtain ⟨c,hc,hc'⟩ := pairedOrder12 F s
  obtain ⟨e,he,he'⟩ := pairedOrder121 F s
  have h2 : IsLeast {z | J2 F s 1 z} a := by
    simpa only [J2,shiftOneDouble,A2] using ha
  have h21 : IsLeast {z | J21 F s 1 z} b := by
    simpa only [J21,J2,shiftOneDouble,shiftOneSingle,shiftOneK₂,A21,A2] using hb
  have h22 : IsLeast {z | J22 F s 1 z} d := by
    simpa only [J22,J2,shiftOneDouble,shiftOneK₂,A22,A2] using hd
  apply (backMin F s hs).unique
  unfold direct backSet
  rcases hp with hp|hp
  · rw [ite_eq_left hp,ite_eq_left hp,
      zeroCell F s hs _ (by simp) h21 (by norm_num) (by norm_num),
      zeroCell F s hs _ (by simp) h22 (by norm_num) (by norm_num),
      zeroCell F s hs _ (by simp) he (by norm_num) (by norm_num)]
    refine ⟨⟨d,b,e,hd.1,hb.1,he'.1,by ring⟩,?_⟩
    rintro _ ⟨_,_,_,hu,hv,hw,rfl⟩
    linarith only [hd.2 hu,hb.2 hv,he'.2 hw]
  · have h3 : p.val ≠ 2 := by omega
    rw [ite_eq_right h3,ite_eq_right h3,ite_eq_left hp,
      zeroCell F s hs _ (by simp) h2 (by norm_num) (by norm_num),
      zeroCell F s hs _ (by simp) h21 (by norm_num) (by norm_num),
      zeroCell F s hs _ (by simp) hc (by norm_num) (by norm_num)]
    refine ⟨⟨a,b,c,ha.1,hb.1,hc'.1,by ring⟩,?_⟩
    rintro _ ⟨_,_,_,hu,hv,hw,rfl⟩
    linarith only [ha.2 hu,hb.2 hv,hc'.2 hw]

end
end Global366
#print axioms Global366.pairedOrder12
#print axioms Global366.pairedOrder121
#print axioms Global366.back_eq_direct
