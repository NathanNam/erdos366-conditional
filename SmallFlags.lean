import Bridge366

/-! The flags below the weight cutoff have twelve possible first rows
up to sign. The finite check uses only the primitive row, with possible
common factors 2 and 3 excluded by the determinant. -/
namespace Global366
open Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def shortLines : Finset (ℤ × ℤ) :=
  {(0,1),(1,-1),(1,0),
   (1,-2),(1,1),(2,-1),
   (1,-3),(1,2),(2,-3),(2,1),(3,-2),(3,-1)}

theorem shortLines_card : shortLines.card = 12 := by decide +kernel

theorem shortLines_distinct : ∀ a ∈ shortLines, ∀ b ∈ shortLines,
    a.1 * b.2 = a.2 * b.1 → a = b := by decide +kernel

def lineForm (a : ℤ × ℤ) : ℤ := a.1^2+a.1*a.2+a.2^2

theorem shortLines_count :
    (shortLines.filter (fun a => lineForm a = 1)).card = 3 ∧
    (shortLines.filter (fun a => lineForm a = 3)).card = 3 ∧
    (shortLines.filter (fun a => lineForm a = 7)).card = 6 := by decide +kernel

theorem below_cutoff_iff (f : Flag) : flagHeight f < Bsource/2 ↔ f.form ≤ 12 := by
  have hpos : (1:ℝ) ≤ f.form := by exact_mod_cast f.form_pos
  have ha : 0 < (4/3:ℝ)*(f.form:ℝ)^2 := by
    have : 0 < (f.form:ℝ) := by linarith
    positivity
  rw [flagHeight, f.height, Bsource_eq,
    show Real.log 15 / 2 = Real.log ((15:ℝ)^2) / 4 by rw [Real.log_pow]; norm_num; ring,
    div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 4),
    Real.log_lt_log_iff ha (by norm_num)]
  constructor
  · intro h
    by_contra! hgt
    have he : 13 ≤ (f.form:ℝ) := by exact_mod_cast (show (13:ℤ) ≤ f.form by omega)
    nlinarith
  · intro h
    have he : (f.form:ℝ) ≤ 12 := by exact_mod_cast h
    nlinarith

theorem shortLines_realized (a : ℤ × ℤ) (h : a ∈ shortLines) :
    ∃ f : Flag, (f.i, f.j) = a ∧ flagHeight f < Bsource/2 := by
  have H : ∀ u ∈ shortLines, lineForm u ≤ 12 ∧
      ∃ k ∈ Finset.Icc (-1:ℤ) 1, ∃ l ∈ Finset.Icc (-1:ℤ) 1, u.1*l-u.2*k=1 := by
    decide +kernel
  obtain ⟨he,k,_,l,_,hd⟩ := H a h
  exact ⟨⟨a.1,a.2,k,l,hd⟩,rfl,(below_cutoff_iff _).mpr he⟩

private theorem check_box :
    ∀ i ∈ Finset.Icc (-4 : ℤ) 4, ∀ j ∈ Finset.Icc (-4 : ℤ) 4,
      i^2+i*j+j^2 ≤ 12 → ¬ (2 ∣ i ∧ 2 ∣ j) → ¬ (3 ∣ i ∧ 3 ∣ j) →
        ((i,j) ∈ shortLines ∨ (-i,-j) ∈ shortLines) := by decide +kernel

private theorem coord_bound (i j : ℤ) (h : i^2+i*j+j^2 ≤ 12) :
    i ∈ Finset.Icc (-4:ℤ) 4 := by
  have hs : i^2 ≤ 16 := by nlinarith [sq_nonneg (i+2*j)]
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

theorem shortFlag_mem (f : Flag) (h : flagHeight f < Bsource/2) :
    (f.i,f.j) ∈ shortLines ∨ (-f.i,-f.j) ∈ shortLines := by
  have h0 := (below_cutoff_iff f).mp h
  unfold Flag.form at h0
  have prim {d : ℤ} (hd : ¬ d ∣ 1) : ¬ (d ∣ f.i ∧ d ∣ f.j) := by
    intro he
    apply hd
    rw [← f.det]
    exact dvd_sub (dvd_mul_of_dvd_left he.1 _) (dvd_mul_of_dvd_left he.2 _)
  exact check_box f.i (coord_bound _ _ h0) f.j (coord_bound _ f.i (by nlinarith))
    h0 (prim (by decide)) (prim (by decide))

theorem shortFlag (f : Flag) (h : flagHeight f < Bsource/2) :
    f.form = 1 ∨ f.form = 3 ∨ f.form = 7 := by
  have H : ∀ a ∈ shortLines, lineForm a = 1 ∨ lineForm a = 3 ∨ lineForm a = 7 := by
    decide +kernel
  rcases shortFlag_mem f h with h1|h1 <;> simpa [lineForm,Flag.form] using H _ h1

end
end Global366
#print axioms Global366.shortLines_card
#print axioms Global366.shortLines_distinct
#print axioms Global366.shortLines_count
#print axioms Global366.below_cutoff_iff
#print axioms Global366.shortLines_realized
#print axioms Global366.shortFlag_mem
#print axioms Global366.shortFlag
