import DirectMin
import BackMin
import SpectralW

/-! The local source formula as actual minima with continuous extension.
The output of the integral is unique and is computed by D. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable (F : Fontaine p) (s : ℂ_[p]) {w a b d : ℝ}

def CellMinimum (J : F.A → ℝ → Prop) (w a b d : ℝ) : Prop :=
  ∃ L, MinimumCurve F J w a b L ∧ d = ∫ r in a..b, L r

theorem cell_minimum {J : F.A → ℝ → Prop} (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    (hw : 0 ≤ w) (ha : 0 < a) (hab : a < b) :
    CellMinimum F J w a b d ↔ d = cell F J w a b := by
  constructor
  · rintro ⟨L,hL,rfl⟩
    exact (cell_equal F J ha hab hw ((minima_iff F s hj).mp hL)).symm
  · rintro rfl
    exact ⟨_,minimum_curve F s hs hj hw ha hab,rfl⟩

def ThreeCells (J K L : F.A → ℝ → Prop) (w a b c e d : ℝ) : Prop :=
  ∃ x y z, CellMinimum F J w a b x ∧ CellMinimum F K w b c y ∧
    CellMinimum F L w c e z ∧ d=x+y+z

theorem three_minimum {J K L : F.A → ℝ → Prop} (hs : VBound p.val s 0)
    (hj : J ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    (hk : K ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    (hl : L ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    {c e : ℝ} (hw : 0 ≤ w) (ha : 0<a) (hab : a<b) (hbc : b<c) (hce : c<e) :
    ThreeCells F J K L w a b c e d ↔
      d=cell F J w a b + cell F K w b c + cell F L w c e := by
  unfold ThreeCells
  simp only [cell_minimum F s hs hj hw ha hab,cell_minimum F s hs hk hw (ha.trans hab) hbc,
    cell_minimum F s hs hl hw ((ha.trans hab).trans hbc) hce]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,he⟩
    exact he
  · exact fun he => ⟨_,_,_,rfl,rfl,rfl,he⟩

/-- Reciprocal base frequency r. The data are the slots with
orders within each cell and the four reciprocal endpoints. -/
def Forward (w d : ℝ) : Prop :=
  if p.val=2 then ThreeCells F (J21 F s) (J22 F s) (J121 F s) w (1/2) (8/15) (4/5) 1 d
  else if p.val=3 then ThreeCells F (J2 F s) (J21 F s) (J12 F s) w (1/3) (3/5) (4/5) 1 d
  else ThreeCells F (J1 F s) (J2 F s) (J1 F s) w (1/5) (4/15) (4/5) 1 d

theorem forward_iff (hs : VBound p.val s 0) (hw : 0 ≤ w) :
    Forward F s w d ↔ d = direct F s w := by
  unfold Forward direct
  split_ifs <;> apply three_minimum F s hs _ _ _ hw <;> norm_num

/-- Place contribution Dᵥ⁰ in natural logarithmic units, before
the scalar correction. For the alternate order, weight zero makes
all three sets constant in r, so their lengths enter backSet. -/
def LocalMinimum (t : Test p) (price : ℝ) : Prop :=
  ∃ z : ℝ, price = z * Real.log p.val ∧
    if t.middle then IsLeast (backSet (prism p) t.s) z
    else Forward (prism p) t.s t.w z

theorem localMinimum_iff {t : Test p} {x y : ℂ_[p]} (h : Fits t x y) (price : ℝ) :
    LocalMinimum t price ↔ price = D t * Real.log p.val := by
  obtain ⟨⟨_,ch⟩,hw,_⟩ := h
  have hs := ch.2.1
  unfold LocalMinimum D
  by_cases m : t.middle=true
  · simp only [ite_eq_left m]
    have hm := backMin (prism p) t.s hs
    constructor
    · rintro ⟨z,hz,hmin⟩
      rw [hz,hmin.unique hm]
    · exact fun he => ⟨_,he,hm⟩
  · simp only [ite_eq_right m,forward_iff _ _ hs hw]
    exact ⟨fun ⟨_,he,hz⟩ => hz ▸ he,fun he => ⟨_,he,rfl⟩⟩

theorem unique_minimum {t : Test p} {x y : ℂ_[p]} (h : Fits t x y) :
    ∃! price, LocalMinimum t price :=
  ⟨_,(localMinimum_iff h _).mpr rfl,fun _ hp => (localMinimum_iff h _).mp hp⟩

end
end Global366
#print axioms Global366.cell_minimum
#print axioms Global366.three_minimum
#print axioms Global366.forward_iff
#print axioms Global366.localMinimum_iff
#print axioms Global366.unique_minimum
