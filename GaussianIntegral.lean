import ColumnCell
import ReadOrder

/-! Integrate the upper bounds for the three binary cells. On the
first interval, w/r ≤ 2w gives a uniform bound without logarithms. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 intervalIntegral
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {w : ℝ}

theorem cell_upper_const (J : F.A → ℝ → Prop)
    (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s, J2 F s, J21 F s, J22 F s, J12 F s, J121 F s])
    (k : ℝ) {l u : ℝ} (hl : 0<l) (hlu : l<u) (hw : 0≤w)
    (test : ∀ r ∈ Set.Icc l u, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
      ∃ a, J U a ∧ a ≤ k) :
    cell F J w l u ≤ (u-l)*k := by
  obtain ⟨L,hL⟩ := cells F s hs J hj w l u hl hlu hw
  rw [cell_equal F J hl hlu hw hL,← smul_eq_mul,← integral_const]
  apply integral_mono_on hlu.le (hL.1.intervalIntegrable_of_Icc hlu.le) intervalIntegrable_const
  intro x hx
  by_contra! h
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousWithinAt_iff.mp (hL.1 x hx) _ (sub_pos.mpr h)
  obtain ⟨r,hr,hd,U,ht,hu⟩ := realizable_near F hl hlu hw hx hδ
  obtain ⟨a,hj',ha⟩ := test r hr U ht hu
  have hle : L r ≤ k := ((hL.2 r hr U ht hu).1 hj').trans ha
  have he := hm hr hd
  rw [Real.dist_eq,abs_lt] at he
  linarith

theorem gaussianIntegral (hp : p.val=2) (hs : VBound p.val s 0) (hw : 0 ≤ w)
    (htest : ∀ (x : ℝ), 0 ≤ x → ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (x/2) →
      (∃ a, J21 F s U a ∧ a ≤ -1/2 + x/2) ∧ (∃ a, J22 F s U a ∧ a ≤ 0) ∧
      (∃ a, J121 F s U a ∧ a ≤ 1)) :
    direct F s w ≤ 11/60 + w/30 := by
  have h1 := cell_upper_const F (J21 F s) hs (by simp) (-1/2+w)
    (l:=1/2) (u:=8/15) (by norm_num) (by norm_num) hw (by
      intro r hr U ht hu
      have hr' : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
      have he : w/r ≤ 2*w := (div_le_iff₀ hr').mpr (by nlinarith [hr.1])
      obtain ⟨a,ha,h⟩ := (htest _ (div_nonneg hw hr'.le) U ht hu).1
      exact ⟨a,ha,by linarith⟩)
  have h2 := cell_upper_const F (J22 F s) hs (by simp) 0
    (l:=8/15) (u:=4/5) (by norm_num) (by norm_num) hw (by
      intro r hr U ht hu
      exact (htest _ (div_nonneg hw (le_trans (by norm_num) hr.1)) U ht hu).2.1)
  have h3 := cell_upper_const F (J121 F s) hs (by simp) 1
    (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw (by
      intro r hr U ht hu
      exact (htest _ (div_nonneg hw (le_trans (by norm_num) hr.1)) U ht hu).2.2)
  rw [direct,ite_eq_left hp]
  linarith only [h1,h2,h3]

end
end Global366
#print axioms Global366.cell_upper_const
#print axioms Global366.gaussianIntegral
