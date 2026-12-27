import FromPoint
import MinRead

/-! The minima for each shifted set are achieved by choosing
a maximizing column separately on each successive kernel. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} (F : Fontaine p)
variable (s : ℂ_[p]) {U : F.A} {j : ℕ} {H : Col F → Prop} {x : ℝ}

def MinIf (P : ℝ → Prop) := (∃ z, P z) → ∃ z, IsLeast {a | P a} z

private theorem upper_norm {L : Type} [NormedField L] {a b : L} {v w : ℝ}
    (ha : VExact p.val a v) (hb : VExact p.val b w) (h : ‖b‖ ≤ ‖a‖) : v ≤ w :=
  hb.bound_iff.mp (h.trans ha.bound)

theorem minPair (hu : F.atShift j U ≠ 0) (hh : Good F H) :
    MinIf (JSingle F s U j H) ∧ MinIf (JDouble F s U j H) := by
  obtain ⟨_,_,⟨X,hx,hX⟩,⟨Y,hy,hk,hY⟩⟩ := bestRead F s (U^2) j hh
  obtain ⟨z,hz⟩ := exists_rep F j hu s X
  obtain ⟨t,ht⟩ := exists_rep F j hu s Y
  have he : fst t=0 := (K1_iff F hu ht).mp hk
  have first_max (A : Col F) (a : DualNumber ℂ_[p]) (h : H A)
      (hr : Represents F j U s A a) : ‖fst a‖ ≤ ‖fst z‖ := by
    have hm := hX A h
    rw [(restored F j hr ht he).1,(restored F j hz ht he).1,norm_mul,norm_mul] at hm
    exact le_of_mul_le_mul_left hm (norm_pos_iff.mpr hu)
  have second_max (A : Col F) (a : DualNumber ℂ_[p]) (h : H A)
      (hr : Represents F j U s A a) (h0 : fst a = 0) : ‖-snd a‖ ≤ ‖-snd t‖ := by
    have hm := hY A h (restored F j hz hr h0).2.1
    rw [(restored F j hz hr h0).2.2,(restored F j hz ht he).2.2,norm_mul,norm_mul] at hm
    exact le_of_mul_le_mul_left hm (norm_pos_iff.mpr hu)
  have both (A B : Col F) (a b : DualNumber ℂ_[p]) (ha : H A) (hb : H B)
      (hr : Represents F j U s A a) (hq : Represents F j U s B b) (h0 : fst b=0) :
      ‖fst a * -snd b‖ ≤ ‖fst z * -snd t‖ := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (first_max _ _ ha hr) (second_max _ _ hb hq h0)
      (norm_nonneg _) (norm_nonneg _)
  constructor
  · rintro ⟨_,A,a,ha,hr,hv⟩
    have hn := (norm_pos_iff.mpr hv.ne).trans_le (first_max _ _ ha hr)
    obtain ⟨d,hd⟩ := VExact.exists (p:=p.val) (norm_pos_iff.mp hn)
    refine ⟨d,⟨X,z,hx,hz,hd⟩,?_⟩
    rintro _ ⟨B,b,hb,hq,hw⟩
    exact upper_norm hd hw (first_max _ _ hb hq)
  · rintro ⟨_,A,B,a,b,ha,hb,hr,hq,h0,hv⟩
    have hn := (norm_pos_iff.mpr hv.ne).trans_le (both _ _ _ _ ha hb hr hq h0)
    obtain ⟨d,hd⟩ := VExact.exists (p:=p.val) (norm_pos_iff.mp hn)
    refine ⟨d,⟨X,Y,z,t,hx,hy,hz,ht,he,hd⟩,?_⟩
    rintro _ ⟨C,D,c,d,hc,hd',hi,hj,h0',hw⟩
    exact upper_norm hd hw (both _ _ _ _ hc hd' hi hj h0')

theorem minAppend {P Q : ℝ → Prop} {c : ℝ} (m : MinIf P) (n : MinIf Q) (hc : 0 ≤ c) :
    MinIf (fun a => ∃ u v, P u ∧ Q v ∧ a = u + v/c) := by
  rintro ⟨_,u,v,hu,hv,_⟩
  obtain ⟨a,ha,la⟩ := m ⟨u,hu⟩
  obtain ⟨b,hb,lb⟩ := n ⟨v,hv⟩
  refine ⟨_,⟨a,b,ha,hb,rfl⟩,?_⟩
  rintro _ ⟨i,j,hi,hj,rfl⟩
  exact add_le_add (la hi) (div_le_div_of_nonneg_right (lb hj) hc)

theorem jointMin (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) :
    ∀ J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s],
      ∃ z, IsLeast {a | J U a} z := by
  have hn (j : ℕ) := (shifted_depth F ht hu j).ne
  have h0 := bestRead F s (U^2) 0 (good_all F)
  have hk : Good F (K1 F s U 0) := by
    have z := h0.1
    simp only [true_and] at z
    exact z
  have hk' : Good F (K2 F s U 0) := by
    have z := h0.2.1
    simp only [true_and] at z
    exact z
  have hk'' : Good F (fun X => K1 F s U 0 X ∧ K2 F s U 1 X) :=
    (bestRead F s (U^2) 1 hk).2.1
  obtain ⟨m1,m2⟩ := minPair F s (hn 0) (good_all F)
  obtain ⟨m3,m4⟩ := minPair F s (hn 1) hk'
  have m5 := (minPair F s (hn 1) hk).2
  have m6 := (minPair F s (hn 2) hk'').1
  obtain ⟨a,b,c,d,e,f,ha,hb,hc,hd,he,hf⟩ := joint_witness F s ht hu
  have h12 := minAppend m1 m5 (Nat.cast_nonneg (α:=ℝ) p.val)
  intro J hJ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hJ
  rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl
  · exact m1 ⟨_,ha⟩
  · exact m2 ⟨_,hb⟩
  · exact minAppend m2 m3 (Nat.cast_nonneg (α:=ℝ) p.val) ⟨_,hc⟩
  · exact minAppend m2 m4 (Nat.cast_nonneg (α:=ℝ) p.val) ⟨_,hd⟩
  · exact h12 ⟨_,he⟩
  · obtain ⟨u,v,w,h1,h2,h3,ef⟩ := hf
    obtain ⟨a',⟨i,j,i',j',e'⟩,l⟩ := h12 ⟨_,u,v,h1,h2,rfl⟩
    obtain ⟨b',b0,b1⟩ := m6 ⟨_,h3⟩
    refine ⟨_,⟨i,j,b',i',j',b0,rfl⟩,?_⟩
    rintro _ ⟨r,t,g,hr,ht',hg,rfl⟩
    rw [e'] at l
    exact add_le_add (l ⟨r,t,hr,ht',rfl⟩) (div_le_div_of_nonneg_right (b1 hg) (sq_nonneg _))

def MinimumCurve (J : F.A → ℝ → Prop) (w a b : ℝ) (L : ℝ → ℝ) : Prop :=
  ContinuousOn L (Set.Icc a b) ∧
  ∀ r ∈ Set.Icc a b, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
    IsLeast {z | J U z} (L r)

theorem minima_iff {J : F.A → ℝ → Prop}
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    {w a b : ℝ} {L : ℝ → ℝ} :
    MinimumCurve F J w a b L ↔ RealPivots F J w a b L := by
  refine ⟨fun h => ⟨h.1,fun r hr V ht hu => (h.2 r hr V ht hu).isGLB⟩,?_⟩
  intro h
  refine ⟨h.1,?_⟩
  intro r hr V ht hv
  obtain ⟨z,hz⟩ := jointMin F s ht hv J hj
  rw [(h.2 r hr V ht hv).unique hz.isGLB]
  exact hz

theorem minimum_curve {J : F.A → ℝ → Prop} (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    {w a b : ℝ} (hw : 0 ≤ w) (ha : 0 < a) (hab : a < b) :
    MinimumCurve F J w a b (curve F J w a b) := by
  apply (minima_iff F s hj).mpr
  exact Classical.epsilon_spec (cells F s hs J hj w a b ha hab hw)

end
end Global366
#print axioms Global366.minPair
#print axioms Global366.jointMin
#print axioms Global366.minima_iff
#print axioms Global366.minimum_curve
