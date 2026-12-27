import ColumnCell
import MixedWitness
import DirectComparison

/- Integrate the mixed columns and retain the entire overlap correction. -/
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

theorem mixed_two (hp : p.val = 2) (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : VExact p.val s c) :
    direct F s w ≤ bands (G c) (roof c) w + overlapUnits p := by
  let g := G c
  let h := roof c
  have hg : Continuous g := g_continuous c
  have hh : Continuous h := roof_continuous c
  have e0 := cell_upper F s (J21 F s) hs (by simp)
    (B21 2 g h w 0) (1) (l:=1/2) (u:=8/15) (by norm_num) (by norm_num) hw
    (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.2.1
      convert ev using 1
      simp only [B21,g,h,hp,Nat.cast_ofNat]
      ring1)
  have e1 := cell_upper F s (J22 F s) hs (by simp)
    (B22 h w 0) (2) (l:=8/15) (u:=4/5) (by norm_num) (by norm_num) hw
    (B22_cont hh _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.2.2.1
      convert ev using 1
      simp only [B22,h,hp,Nat.cast_ofNat]
      ring1)
  have e2 := cell_upper F s (J121 F s) hs (by simp)
    (B121 g h w 0) (7/4) (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw
    (B121_cont hg hh _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.2.2.2.2
      convert ev using 1
      simp only [B121,g,h,hp,Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num]
      ring1)
  have e := add_le_add (add_le_add e0 e1) e2
  rw [direct,ite_eq_left hp,overlap2 hp]
  have q := binaryBands_eq hg hh w 0
  rw [zero_div,add_zero] at q
  rw [← q]
  unfold binaryBands
  linarith only [e]

theorem mixed_three (hp : p.val = 3) (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : VExact p.val s c) :
    direct F s w ≤ bands (G c) (roof c) w + overlapUnits p := by
  let g := G c
  let h := roof c
  have hg : Continuous g := g_continuous c
  have hh : Continuous h := roof_continuous c
  have e0 := cell_upper F s (J2 F s) hs (by simp)
    (B2 h w) (0) (l:=1/3) (u:=3/5) (by norm_num) (by norm_num) hw
    (B2_cont hh _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.1
      simpa [B2,h] using ev)
  have e1 := cell_upper F s (J21 F s) hs (by simp)
    (B21 3 g h w 0) (2/3) (l:=3/5) (u:=4/5) (by norm_num) (by norm_num) hw
    (B21_cont hg hh _ _ _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.2.1
      convert ev using 1
      simp only [B21,g,h,hp,Nat.cast_ofNat]
      ring1)
  have e2 := cell_upper F s (J12 F s) hs (by simp)
    (B12 g h w) (2/3) (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw
    (B12_cont hg hh _ (by norm_num) (by norm_num)) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.2.2.2.1
      convert ev using 1
      simp only [B12,g,h,hp,Nat.cast_ofNat])
  have e := add_le_add (add_le_add e0 e1) e2
  rw [direct,ite_eq_right (show p.val ≠ 2 by omega),ite_eq_left hp,overlap3 hp]
  rw [← ternaryBands_eq hg hh w]
  unfold ternaryBands
  linarith only [e]

theorem mixed_large (hp : 5 ≤ p.val) (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : VExact p.val s c) :
    direct F s w ≤ bands (G c) (roof c) w + overlapUnits p := by
  let g := G c
  let h := roof c
  have hg : Continuous g := g_continuous c
  have hh : Continuous h := roof_continuous c
  have e0 := cell_upper F s (J1 F s) hs (by simp)
    (fun r => g (w/r)) (0) (l:=1/5) (u:=4/15) (by norm_num) (by norm_num) hw
    (hg.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).1
      simpa using ev)
  have e1 := cell_upper F s (J2 F s) hs (by simp)
    (fun r => h (w/r)) (0) (l:=4/15) (u:=4/5) (by norm_num) (by norm_num) hw
    (hh.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).2.1
      simpa using ev)
  have e2 := cell_upper F s (J1 F s) hs (by simp)
    (fun r => g (w/r)) (0) (l:=4/5) (u:=1) (by norm_num) (by norm_num) hw
    (hg.comp_continuousOn (continuousRatio w (by norm_num) (by norm_num))) (by
      intro r _ U ht hu
      have ev := (mixedWitness F ht hu hc).1
      simpa using ev)
  have e := add_le_add (add_le_add e0 e1) e2
  rw [direct,ite_eq_right (show p.val ≠ 2 by omega),ite_eq_right (show p.val ≠ 3 by omega),overlap5 hp]
  unfold bands
  linarith only [e]

theorem mixed_direct (hs : VBound p.val s 0) (hw : 0≤w)
    (hc : VExact p.val s c) :
    direct F s w ≤ bands (G c) (roof c) w + overlapUnits p := by
  by_cases h : p.val=2
  · exact mixed_two F h hs hw hc
  by_cases h' : p.val=3
  · exact mixed_three F h' hs hw hc
  have h4 : p.val ≠ 4 := by
    intro he
    have hh := p.prop
    rw [he] at hh
    exact (by decide : ¬Nat.Prime 4) hh
  have hv := p.prop.two_le
  exact mixed_large F (by omega) hs hw hc

end
end Global366
#print axioms Global366.mixed_direct
