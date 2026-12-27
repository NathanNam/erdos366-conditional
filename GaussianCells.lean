import GaussianMixed
import GaussianCorrection
import GaussianTail
import GaussianContact
import GaussianIntegral

/-! Uniform bounds for all three binary cells at the Gaussian mark.
The witnesses for an upper bound need not be optimal. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable (F : Fontaine p) {s i : ℂ_[p]} {U : F.A} {x c : ℝ} {t : Test p}

private theorem tripleBound (hx : 0 ≤ x) (hc : c = 0 ∨ c = 1/2) :
    min (x/2) (c-x/2) + (1/2+x-2*min x c + (1:ℝ)-1-min x (c-x))/2 +
      min (3+2*x) (3+c-2*x)/2^2 ≤ 1 := by
  rcases hc with rfl|rfl
  · rw [min_eq_right (by linarith : (0:ℝ)-x/2 ≤ x/2),min_eq_right hx,
      min_eq_right (by linarith : (0:ℝ)-x ≤ x)]
    rw [min_eq_right (by linarith : 3+(0:ℝ)-2*x ≤ 3+2*x)]
    linarith
  · rcases le_total x (1/2) with h|h
    · rw [min_eq_left (by linarith : x/2 ≤ 1/2-x/2),min_eq_left h]
      rcases le_total x (1/2-x) with k|k
      · rw [min_eq_left k]
        linarith only [min_le_left (3+2*x) (3+1/2-2*x)]
      · rw [min_eq_right k]
        linarith only [min_le_right (3+2*x) (3+1/2-2*x)]
    · rw [min_eq_right (by linarith : 1/2-x/2 ≤ x/2),min_eq_right h,
        min_eq_right (by linarith : 1/2-x ≤ x)]
      linarith only [min_le_right (3+2*x) (3+1/2-2*x)]

theorem gaussianCells (hp : p.val=2) (hx : 0 ≤ x) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hc : c = 0 ∨ c = 1/2) (hs : VExact p.val s c) (hd : VExact p.val (F.D s) (-1))
    (he : VExact p.val (s-s^2) (1/2)) :
    (∃ a, J21 F s U a ∧ a ≤ -1/2 + x/2) ∧ (∃ a, J22 F s U a ∧ a ≤ 0) ∧
    (∃ a, J121 F s U a ∧ a ≤ 1) := by
  have hc0 : 0 ≤ c := by rcases hc with rfl|rfl <;> norm_num
  have hpr : (p.val:ℝ) = 2 := by exact_mod_cast hp
  obtain ⟨X,Y,u,v,hX,hY,hv,hg,hh⟩ := (sharp F 0 ht hu hc0 hs hd.bound (.inr hd)).1
  have h1 : J1 F s U (min (x/2) (c-x/2)) := ⟨X,u,trivial,hX,hg⟩
  have h2 : J2 F s U (min x (min (-1) (2*c-x))) := ⟨X,Y,u,v,trivial,trivial,hX,hY,hv,hh⟩
  have h2le := (min_le_right x (min (-1) (2*c-x))).trans (min_le_left _ _)
  obtain ⟨a,b,e,f⟩ := gaussianAxes F hp ht hu hc0 hs
  refine ⟨?_,?_,?_⟩
  · rcases le_total x (c+1) with h|h
    · have ha := gaussianFirst F hp ht hu hc0 hs hd he h
      refine ⟨_,⟨_,_,h2,ha,rfl⟩,?_⟩
      rw [hpr]
      linarith only [h2le,min_le_left x (c-x)]
    · refine ⟨_,⟨_,_,h2,a,rfl⟩,?_⟩
      rw [hpr]
      linarith only [h2le,h,hx]
  · rcases le_total x (c+1) with h|h
    · have ha := gaussianFirst F hp ht hu hc0 hs hd he h
      have hb := gaussianMixed F hp ht hu hc0 hs hd 2 (gaussianTwo F s U) ha
      refine ⟨_,⟨_,_,h2,hb,rfl⟩,?_⟩
      rw [hpr,Nat.cast_ofNat]
      linarith only [h2le]
    · refine ⟨_,⟨_,_,h2,b,rfl⟩,?_⟩
      rw [hpr]
      linarith only [h2le,h]
  · have hz := gaussianPure F hp ht hu hc0 hs he
    have hb := gaussianMixed F hp ht hu hc0 hs hd 1 (gaussianOne F s U) hz
    have hm : JSingle F s U 2 (fun X => K1 F s U 0 X ∧ K2 F s U 1 X)
        (min (3+2*x) (3+c-2*x)) := by
      rcases min_choice (3+2*x) (3+c-2*x) with h|h
      · rwa [h]
      · rwa [h]
    refine ⟨_,⟨_,_,_,h1,hb,hm,rfl⟩,?_⟩
    rw [hpr,Nat.cast_one]
    exact tripleBound hx hc

theorem gaussianBinaryDirect (hp : p.val=2) (hi : i^2 = -1) (hf : Fits t 1 i) :
    direct F t.s t.w ≤ 11/60 + t.w/30 := by
  obtain ⟨hs,hd⟩ := gaussianDepth F hp hi hf
  have he := gaussianContact hp hi hf
  refine gaussianIntegral F hp hf.1.choose_spec.2.1 hf.2.1 ?_
  intro x hx U ht hu
  rcases hs with hs|hs
  · exact gaussianCells F hp hx ht hu (.inl rfl) hs hd he
  · exact gaussianCells F hp hx ht hu (.inr rfl) hs hd he

theorem flag_floor (f : Flag) : 1/30 ≤ flagHeight f := by
  have hf : (1:ℝ) ≤ f.form := by exact_mod_cast f.form_pos
  have h := Real.log_le_log (by norm_num : (0:ℝ)<4/3)
    (show (4:ℝ)/3 ≤ 4/3*f.form^2 by nlinarith)
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at h
  rw [flagHeight,f.height]
  linarith only [h,Real.log_two_gt_d9,Spectral93.log_three.2]

theorem gaussianBinary (hp : p.val=2) (hi : i^2 = -1) (hf : Fits t 1 i) :
    net t ≤ 11/60 * Real.log 2 := by
  have hd := gaussianBinaryDirect (prism p) hp hi hf
  have he : D t = direct (prism p) t.s t.w := by
    unfold D
    split
    · next hm =>
        rw [(hf.2.2 hm).1]
        exact back_eq_direct _ _ hf.1.choose_spec.2.1 (Or.inl hp)
    · rfl
  rw [net,he,hp]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith only [hd,mul_le_mul_of_nonneg_left (flag_floor t.f) hf.2.1]

end
end Global366
#print axioms Global366.gaussianCells
#print axioms Global366.gaussianBinaryDirect
#print axioms Global366.flag_floor
#print axioms Global366.gaussianBinary
