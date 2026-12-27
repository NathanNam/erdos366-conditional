import ColumnBound

/-! Any direct weight beyond this finite bound cannot improve the
zero-weight score. The overlap term includes primes 2 and 3. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Profile366 Fontaine93
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes}

def weightBox (F : Fontaine p) (s : ℂ_[p]) (c : ℝ) : ℝ :=
  2 * (mass*c + overlapUnits p - direct F s 0) / Bsource

theorem Bsource_pos : 0 < Bsource := by
  rw [Bsource_eq]
  exact Real.log_pos (by norm_num)

theorem largeWeight (F : Fontaine p) {w c : ℝ} {s : ℂ_[p]} (hs : VExact p.val s c)
    (hc : 0 ≤ c) (hw : 0 ≤ w) (h : weightBox F s c ≤ w) :
    direct F s w ≤ direct F s 0 := by
  have hd := column_direct F (a := -1) (c := c) (hs.bound.mono hc) hw (Or.inr ⟨hs,rfl⟩)
  rw [weightBox, div_le_iff₀ Bsource_pos] at h
  linarith only [hd,h]

theorem weightBox_nonneg (F : Fontaine p) {c : ℝ} {s : ℂ_[p]} (hs : VExact p.val s c)
    (hc : 0 ≤ c) : 0 ≤ weightBox F s c := by
  have hd := column_direct F (a := -1) (c := c) (hs.bound.mono hc)
    (show (0:ℝ) ≤ 0 from le_rfl) (Or.inr ⟨hs,rfl⟩)
  exact div_nonneg (by linarith only [hd]) Bsource_pos.le

end
end Global366
#print axioms Global366.Bsource_pos
#print axioms Global366.largeWeight
#print axioms Global366.weightBox_nonneg
