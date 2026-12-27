import Dense
import JointGains

/-! The direct order uses the continuous infimum of the actual weighted
outputs. Each cell uses its own continuous extension at both endpoints. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable (F : Fontaine p) (J : F.A → ℝ → Prop)
variable {a b w t : ℝ} {s : ℂ_[p]} {g h : ℝ → ℝ}

def curve (w a b : ℝ) : ℝ → ℝ := Classical.epsilon (RealPivots F J w a b)
def cell (w a b : ℝ) : ℝ := ∫ r in a..b, curve F J w a b r

theorem cell_equal (ha : 0<a) (hab : a<b) (hw : 0≤w) {L : ℝ → ℝ}
    (hL : RealPivots F J w a b L) : cell F J w a b = ∫ r in a..b, L r := by
  have hc : RealPivots F J w a b (curve F J w a b) :=
    Classical.epsilon_spec (show ∃ L, RealPivots F J w a b L from ⟨L,hL⟩)
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab.le]
  exact pivot_unique F ha hab hw hc hL

def Cells (s : ℂ_[p]) : Prop :=
  ∀ K ∈ [J1 F s, J2 F s, J21 F s, J22 F s, J12 F s, J121 F s],
    ∀ w a b : ℝ, 0<a → a<b → 0≤w → ∃ L, RealPivots F K w a b L

theorem cell_lower (hc : Cells F s)
    (hj : J ∈ [J1 F s, J2 F s, J21 F s, J22 F s, J12 F s, J121 F s])
    (ha : 0<a) (hab : a<b) (hw : 0≤w)
    (hg : ContinuousOn g (Set.uIcc a b))
    (lower : ∀ r ∈ Set.Icc a b, ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (w/r/2) →
      ∀ z, J U z → g r ≤ z) :
    (∫ r in a..b, g r) ≤ cell F J w a b := by
  obtain ⟨L,hL⟩ := hc J hj w a b ha hab hw
  rw [cell_equal F J ha hab hw hL]
  rw [Set.uIcc_of_le hab.le] at hg
  exact pivot_integral F ha hab hw hg hL lower

def direct (s : ℂ_[p]) (w : ℝ) :=
  if p.val = 2 then
    cell F (J21 F s) w (1/2) (8/15) + cell F (J22 F s) w (8/15) (4/5) +
    cell F (J121 F s) w (4/5) 1
  else if p.val = 3 then
    cell F (J2 F s) w (1/3) (3/5) + cell F (J21 F s) w (3/5) (4/5) +
    cell F (J12 F s) w (4/5) 1
  else
    cell F (J1 F s) w (1/5) (4/15) + cell F (J2 F s) w (4/15) (4/5) +
    cell F (J1 F s) w (4/5) 1

theorem direct_two (hp : p.val=2) (hc : Cells F s) (hw : 0≤w)
    (hi : Isolated F s g h) (he : Extra F s g h w t) :
    bands g h w + t/4 ≤ direct F s w := by
  have hg := hi.1
  have hh := hi.2.1
  rw [direct,ite_eq_left hp,← binaryBands_eq hg hh w t]
  unfold binaryBands
  apply add_le_add
  · apply add_le_add
    · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
        (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) ?_
      intro r hr U ht hu z hz
      exact bound21 F hp hi he ht hu ⟨hr.1,hr.2.trans (by norm_num)⟩ hz
    · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
        (B22_cont hh _ _ (by norm_num) (by norm_num)) ?_
      intro r hr U ht hu z hz
      exact bound22 F hp hi he ht hu ⟨le_trans (by norm_num) hr.1,hr.2.trans (by norm_num)⟩ hz
  · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
      (B121_cont hg hh _ _ (by norm_num) (by norm_num)) ?_
    intro r hr U ht hu z hz
    exact bound121 F hp hi he ht hu ⟨le_trans (by norm_num) hr.1,hr.2⟩ hz

theorem direct_three (hp : p.val=3) (hc : Cells F s) (hw : 0≤w)
    (hi : Isolated F s g h) : bands g h w ≤ direct F s w := by
  have hg := hi.1
  have hh := hi.2.1
  rw [direct,ite_eq_right (show p.val≠2 by omega),ite_eq_left hp,← ternaryBands_eq hg hh w]
  unfold ternaryBands
  apply add_le_add
  · apply add_le_add
    · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
        (B2_cont hh _ (by norm_num) (by norm_num)) ?_
      exact fun _ _ _ ht hu _ hz => bound2 F hi ht hu hz
    · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
        (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) ?_
      exact fun _ _ _ ht hu _ hz => bound21_three F hp hi ht hu hz
  · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
      (B12_cont hg hh _ (by norm_num) (by norm_num)) ?_
    exact fun _ _ _ ht hu _ hz => bound12 F hp hi ht hu hz

theorem direct_large (hp : 3 < p.val) (hc : Cells F s) (hw : 0≤w)
    (hi : Isolated F s g h) : bands g h w ≤ direct F s w := by
  rw [direct,ite_eq_right (show p.val≠2 by omega),ite_eq_right (show p.val≠3 by omega)]
  unfold bands
  apply add_le_add
  · apply add_le_add
    · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
        (hi.1.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) ?_
      exact fun _ _ _ ht hu _ hz => bound1 F hi ht hu hz
    · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
        (hi.2.1.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) ?_
      exact fun _ _ _ ht hu _ hz => bound2 F hi ht hu hz
  · refine cell_lower F _ hc (by simp) (by norm_num) (by norm_num) hw
      (hi.1.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) ?_
    exact fun _ _ _ ht hu _ hz => bound1 F hi ht hu hz

theorem direct_lower (hc : Cells F s) (hw : 0≤w)
    (hi : Isolated F s g h) (he : Extra F s g h w t) :
    bands g h w + t/4 ≤ direct F s w := by
  by_cases hp : p.val=2
  · exact direct_two F hp hc hw hi he
  have ht := he.resolve_right (fun h => hp h.1)
  rw [ht,zero_div,add_zero]
  by_cases h3 : p.val=3
  · exact direct_three F h3 hc hw hi
  have := p.prop.two_le
  exact direct_large F (by omega) hc hw hi

end
end Global366
#print axioms Global366.cell_equal
#print axioms Global366.direct_lower
