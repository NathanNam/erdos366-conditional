import Fontaine93
import Pivot93

/-! The actual first two readings in a Fontaine prism. Work in the shifted
flag basis, with the common inverse bracket cleared. The image of ξ is
−ε in the dual numbers, so the second reading uses minus the ε coefficient.
No minimum-attainment assumption is needed. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

/-- The row has constant algebraic coefficient s in the dual model. -/
def value (R : F.A) (s : ℂ_[p]) (Y : F.A × F.A) : DualNumber ℂ_[p] :=
  F.dual (F.frob j (R*Y.1)) + inl s * F.dual (F.frob j Y.2)

def first (R : F.A) (s : ℂ_[p]) (Y : F.A × F.A) : ℂ_[p] := fst (value F j R s Y)
def second (R : F.A) (s : ℂ_[p]) (Y : F.A × F.A) : ℂ_[p] := -snd (value F j R s Y)

theorem first_eq (R : F.A) (s : ℂ_[p]) (Y : F.A × F.A) :
    first F j R s Y = F.atShift j R * F.atShift j Y.1 + s * F.atShift j Y.2 := by
  simp [first, value, Fontaine.atShift_apply]

theorem lo (Z : F.A) : VBound p.val (F.atShift j Z) 0 := by
  simpa [VBound] using F.norm_atShift_le j Z

theorem small (hs : VBound p.val s c) (hc : 0 ≤ c) : ‖s‖ ≤ 1 := by
  simpa [VBound] using hs.mono hc

/-- A kernel decomposition inside A. The second output is an actual
evaluation of Z plus the coefficient term. -/
theorem second_eq {R : F.A} {Y : F.A × F.A} (hs : ‖s‖ ≤ 1)
    (hk : first F j R s Y = 0) :
    ∃ Z : F.A, R*Y.1 + F.br j s * Y.2 = F.ξ j * Z ∧
      second F j R s Y = F.atShift j Z + F.D s * F.atShift j Y.2 := by
  have h0 : F.atShift j (R*Y.1 + F.br j s * Y.2) = 0 := by
    rw [map_add, map_mul, map_mul, F.br_spec j hs, ← first_eq, hk]
  obtain ⟨Z,hZ⟩ := F.dvd_of_atShift h0
  refine ⟨Z,hZ,?_⟩
  have h := congrArg (fun a => snd (F.dual (F.frob j a))) hZ
  simp only [map_add, map_mul, F.frob_br, F.frob_ξ, snd_add, DualNumber.snd_mul,
    F.fst_dual, F.θ_param, F.snd_dual_param, F.D_of hs, F.bracket_spec hs] at h
  unfold second value
  simp only [snd_add, DualNumber.snd_mul, fst_inl, snd_inl, F.fst_dual, map_mul,
    Fontaine.atShift_apply]
  linear_combination -h

/-- Divisibility in the tilt keeps the quotient by ξ at the common
depth. This works for any two Teichmüller coefficients. -/
theorem common_factor {R S : F.A} (hr : R ∈ F.T) (ht : S ∈ F.T)
    (hr0 : F.atShift j R ≠ 0)
    (hrb : VBound p.val (F.atShift j R) c) (hsb : VBound p.val (F.atShift j S) c)
    {A B Z : F.A} (hZ : R*A + S*B = F.ξ j * Z) :
    VBound p.val (F.atShift j Z) c := by
  have key (T : F.A) (hb : VBound p.val (F.atShift j T) c)
      (hn : F.atShift j T ≠ 0) (htd : T ∣ F.ξ j * Z) :
      VBound p.val (F.atShift j Z) c := by
    obtain ⟨L,hl⟩ := htd
    have hl0 := congrArg (F.atShift j) hl
    rw [map_mul, F.atShift_ξ, zero_mul, map_mul] at hl0
    obtain ⟨M,hm⟩ := F.dvd_of_atShift ((mul_eq_zero.mp hl0.symm).resolve_left hn)
    rw [hm, mul_left_comm] at hl
    have e := mul_left_cancel₀ (F.ξ_ne j) hl
    rw [e, map_mul]
    simpa using hb.mul (lo F j M)
  rcases le_total ‖F.θ S‖ ‖F.θ R‖ with h|h
  · exact key R hrb hr0 (hZ ▸ dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (F.T_dvd hr ht h) _))
  · have hn : S ≠ 0 := by
      intro he
      rw [he, map_zero, norm_zero] at h
      exact hr0 (by rw [F.T_zero_of hr (norm_le_zero_iff.mp h), map_zero])
    exact key S hsb (F.atShift_T_ne j ht hn)
      (hZ ▸ dvd_add (dvd_mul_of_dvd_left (F.T_dvd ht hr h) _) (dvd_mul_right _ _))

theorem primary {R : F.A} (hr : VBound p.val (F.atShift j R) x)
    (hs : VBound p.val s c) (Y : F.A × F.A) :
    VBound p.val (first F j R s Y) (min x c) := by
  rw [first_eq]
  simpa using (hr.mul (lo F j Y.1)).add_min (hs.mul (lo F j Y.2))

/-- The two outputs may be taken on *different* columns, as required
for independent pivot minima. The first kernel gives the determinant. -/
theorem product {R : F.A} (ht : R ∈ F.T) (hr : VExact p.val (F.atShift j R) x)
    (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    (X Y : F.A × F.A) (hk : first F j R s Y = 0) :
    VBound p.val (first F j R s X * second F j R s Y)
      (min (2*min x c) (x+d)) := by
  have hu := small hs hc
  obtain ⟨Z,hZ,h2⟩ := second_eq F j hu hk
  have hS : VBound p.val (F.atShift j (F.br j s)) (min x c) := by
    rw [F.br_spec j hu]
    exact hs.mono (min_le_right ..)
  have hz := common_factor F j ht (F.br_mem j s) hr.ne
    (hr.bound.mono (min_le_left x c)) hS hZ
  have det : first F j R s X * (F.D s * F.atShift j Y.2) =
      (F.atShift j R * F.D s) * F.atShift j (X.1*Y.2 - Y.1*X.2) := by
    rw [first_eq] at hk
    rw [first_eq, map_sub, map_mul, map_mul]
    linear_combination F.D s * F.atShift j X.2 * hk
  rw [h2, mul_add, det, two_mul]
  exact ((primary F j hr.bound hs X).mul hz).add_min (by
    simpa using (hr.bound.mul hd).mul (lo F j (X.1*Y.2 - Y.1*X.2)))

end
end Read366
