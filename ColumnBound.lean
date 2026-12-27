import ColumnCell
import ColumnWitness
import BackColumn

/- Integrate the two trial columns and recover the exact scalar contact. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable (F : Fontaine p) {s : ℂ_[p]} {c a w : ℝ}

theorem column_two (hp : p.val = 2) (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val s c ∧ a= -1)) :
    direct F s w ≤ mass*c + a*w*Bsource/2 + overlapUnits p := by
  let g := simpleLine c a
  let h := doubleLine c a
  have hg : Continuous g := simple_cont c a
  have hh : Continuous h := double_cont c a
  have e0 := cell_upper F s (J21 F s) hs (by simp)
    (B21 2 g h w 0) (1) (l:=1/2) (u:=8/15) (by norm_num) (by norm_num) hw
    (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.2.1
      convert ev using 1
      simp only [B21,g,h,simpleLine,doubleLine,hp,Nat.cast_ofNat]
      ring)
  have e1 := cell_upper F s (J22 F s) hs (by simp)
    (B22 h w 0) (2) (l:=8/15) (u:=4/5) (by norm_num) (by norm_num) hw
    (B22_cont hh _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.2.2.1
      convert ev using 1
      simp only [B22,h,doubleLine,hp,Nat.cast_ofNat]
      ring)
  have e2 := cell_upper F s (J121 F s) hs (by simp)
    (B121 g h w 0) (7/4) (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw
    (B121_cont hg hh _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.2.2.2.2
      convert ev using 1
      simp only [B121,g,h,simpleLine,doubleLine,hp,Nat.cast_ofNat]
      ring)
  have e := add_le_add (add_le_add e0 e1) e2
  have b : bands g h w = mass*c + a*w*Bsource/2 := line_integral c a w
  rw [direct,ite_eq_left hp,overlap2 hp,← b]
  have q := binaryBands_eq hg hh w 0
  rw [zero_div,add_zero] at q
  rw [← q]
  unfold binaryBands
  linarith only [e]

theorem column_three (hp : p.val = 3) (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val s c ∧ a= -1)) :
    direct F s w ≤ mass*c + a*w*Bsource/2 + overlapUnits p := by
  let g := simpleLine c a
  let h := doubleLine c a
  have hg : Continuous g := simple_cont c a
  have hh : Continuous h := double_cont c a
  have e0 := cell_upper F s (J2 F s) hs (by simp)
    (B2 h w) (0) (l:=1/3) (u:=3/5) (by norm_num) (by norm_num) hw
    (B2_cont hh _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.1
      convert ev using 1
      simp only [B2,h,doubleLine]
      ring)
  have e1 := cell_upper F s (J21 F s) hs (by simp)
    (B21 3 g h w 0) (2/3) (l:=3/5) (u:=4/5) (by norm_num) (by norm_num) hw
    (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.2.1
      convert ev using 1
      simp only [B21,g,h,simpleLine,doubleLine,hp,Nat.cast_ofNat]
      ring)
  have e2 := cell_upper F s (J12 F s) hs (by simp)
    (B12 g h w) (2/3) (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw
    (B12_cont hg hh _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.2.2.2.1
      convert ev using 1
      simp only [B12,g,h,simpleLine,doubleLine,hp,Nat.cast_ofNat]
      ring)
  have e := add_le_add (add_le_add e0 e1) e2
  have b : bands g h w = mass*c + a*w*Bsource/2 := line_integral c a w
  rw [direct,ite_eq_right (show p.val ≠ 2 by omega),ite_eq_left hp,overlap3 hp,← b]
  rw [← ternaryBands_eq hg hh w]
  unfold ternaryBands
  linarith only [e]

theorem column_large (hp : 5 ≤ p.val) (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val s c ∧ a= -1)) :
    direct F s w ≤ mass*c + a*w*Bsource/2 + overlapUnits p := by
  let g := simpleLine c a
  let h := doubleLine c a
  have hg : Continuous g := simple_cont c a
  have hh : Continuous h := double_cont c a
  have e0 := cell_upper F s (J1 F s) hs (by simp)
    (fun r => g (w/r)) (0) (l:=1/5) (u:=4/15) (by norm_num) (by norm_num) hw
    (hg.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).1
      convert ev using 1
      simp only [g,simpleLine]
      ring)
  have e1 := cell_upper F s (J2 F s) hs (by simp)
    (fun r => h (w/r)) (0) (l:=4/15) (u:=4/5) (by norm_num) (by norm_num) hw
    (hh.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).2.1
      convert ev using 1
      simp only [h,doubleLine]
      ring)
  have e2 := cell_upper F s (J1 F s) hs (by simp)
    (fun r => g (w/r)) (0) (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw
    (hg.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) (by
      intro r _ U ht hu
      have ev := (columnWitness F ht hu hc).1
      convert ev using 1
      simp only [g,simpleLine]
      ring)
  have e := add_le_add (add_le_add e0 e1) e2
  have b : bands g h w = mass*c + a*w*Bsource/2 := line_integral c a w
  rw [direct,ite_eq_right (show p.val ≠ 2 by omega),ite_eq_right (show p.val ≠ 3 by omega),overlap5 hp,← b]
  unfold bands
  linarith only [e]

theorem column_direct (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val s c ∧ a= -1)) :
    direct F s w ≤ mass*c + a*w*Bsource/2 + overlapUnits p := by
  by_cases h : p.val=2
  · exact column_two F h hs hw hc
  by_cases h' : p.val=3
  · exact column_three F h' hs hw hc
  have h4 : p.val ≠ 4 := by
    intro he
    have hh := p.prop
    rw [he] at hh
    exact (by decide : ¬Nat.Prime 4) hh
  have hv := p.prop.two_le
  exact column_large F (by omega) hs hw hc

theorem column_D {t : Test p} {x y : ℂ_[p]} (ht : Fits t x y)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val t.s c ∧ a= -1)) :
    D t ≤ mass*c + a*t.w*Bsource/2 + overlapUnits p := by
  obtain ⟨⟨_,ch⟩,hw,hm⟩ := ht
  unfold D
  split
  · next h =>
      obtain ⟨hz,hp⟩ := hm h
      rw [hz,mul_zero,zero_mul,zero_div,add_zero]
      exact backColumn (prism p) hp (hc.imp And.left And.left)
  · exact column_direct (prism p) ch.2.1 hw hc

theorem column_log {t : Test p} {x y : ℂ_[p]} (ht : Fits t x y)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val t.s c ∧ a= -1)) :
    D t * Real.log p.val - Cprime p/2 ≤
      mass*(c*Real.log p.val) + a*(t.w*Real.log p.val)*Bsource/2 + Cprime p/2 := by
  have hl := mul_le_mul_of_nonneg_right (column_D ht hc) (Real.log_natCast_nonneg p.val)
  rw [Cprime_pair]
  unfold overlapUnits at hl
  linarith only [hl]

end
end Global366
#print axioms Global366.column_direct
#print axioms Global366.column_D
#print axioms Global366.column_log
