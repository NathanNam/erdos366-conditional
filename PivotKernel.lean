import PivotPoint
import PivotSubstitution

/-! Successive vanishing kernels in arbitrary degree.
Rows are read in decreasing i inside each offset. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {A : Type} [CommRing A] {P : Point p A}
variable {n : ℕ} {M : ℕ → ℕ → A}

/-- Ordinary row multiplication. Only indices 0 through n are used. -/
def applyRow (n : ℕ) (M : ℕ → ℕ → A) (i : ℕ) (u : ℕ → A) : A :=
  ∑ l ∈ range (n+1), M i l * u l

/-- The two structural tests on entries. Neither is a kernel condition. -/
structure Tri (P : Point p A) (n : ℕ) (M : ℕ → ℕ → A) : Prop where
  order (i l : ℕ) (hi : i ≤ n) (hl : l ≤ n) : P.ξ^(i-l) ∣ M i l
  nz (i : ℕ) (hi : i ≤ n) : P.θ (M i i) ≠ 0

def Vanish (P : Point p A) (n : ℕ) (M : ℕ → ℕ → A) (b : ℕ) (u : ℕ → A) : Prop :=
  ∀ i ≤ n, P.ξ^(min b i) ∣ applyRow n M i u
def Columns (P : Point p A) (n b : ℕ) (u : ℕ → A) : Prop :=
  ∀ l ≤ n, P.ξ^(min b l) ∣ u l
def Before (P : Point p A) (n : ℕ) (M : ℕ → ℕ → A) (b i : ℕ) (u : ℕ → A) : Prop :=
  Vanish P n M b u ∧ ∀ l, i < l → l ≤ n → P.ξ^(b+1) ∣ applyRow n M l u
def Above (P : Point p A) (n b i : ℕ) (u : ℕ → A) : Prop :=
  ∀ l, i < l → l ≤ n → P.ξ^(b+1) ∣ u l

namespace Tri
variable (h : Tri P n M) {b i : ℕ} {u : ℕ → A}
include h

theorem cols_suffice (hc : Columns P n b u) : Vanish P n M b u := by
  intro j hj
  apply dvd_sum
  intro l hl
  have hl' := Nat.lt_succ_iff.mp (mem_range.mp hl)
  exact (pow_dvd_pow P.ξ (show min b j ≤ (j-l)+min b l by omega)).trans
    (by rw [pow_add]; exact mul_dvd_mul (h.order _ _ hj hl') (hc l hl'))

/-- Earlier rows kill all columns to the right. The divisibility of
the binomial coefficients' products removes every column to the left. -/
theorem separate (hb : b < i) (hi : i ≤ n) (hc : Columns P n b u) (ha : Above P n b i u) :
    ∃ w, applyRow n M i u = P.ξ^(b+1) * w + M i i * u i := by
  unfold applyRow
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.lt_succ_iff.mpr hi))]
  suffices P.ξ^(b+1) ∣ ∑ l ∈ (range (n+1)).erase i, M i l*u l by
    obtain ⟨w,hw⟩ := this
    exact ⟨w,by rw [hw]⟩
  apply dvd_sum
  intro l hl
  obtain ⟨hne,hm⟩ := mem_erase.mp hl
  have hl' := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine (pow_dvd_pow P.ξ (show b+1 ≤ (i-l)+min b l by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul (h.order _ _ hi hl') (hc _ hl')
  · exact dvd_mul_of_dvd_right (ha _ hgt hl') _

theorem active_iff (hb : b < i) (hi : i ≤ n) (hc : Columns P n b u) (ha : Above P n b i u) :
    P.ξ^(b+1) ∣ applyRow n M i u ↔ P.ξ^(b+1) ∣ u i := by
  obtain ⟨w,hw⟩ := h.separate hb hi hc ha
  rw [hw,dvd_add_right (dvd_mul_right _ _),P.cancel (h.nz i hi)]

theorem earlier (hb : b ≤ i) (hi : i ≤ n) (hc : Columns P n b u) :
    (∀ l, i < l → l ≤ n → P.ξ^(b+1) ∣ applyRow n M l u) ↔ Above P n b i u := by
  constructor
  · intro hr
    apply Nat.decreasingInduction' (P:=fun k => Above P n b k u) _ hi
    · intro l hl hl'
      omega
    · intro k hk hk' ht l hkl hl
      by_cases he : l = k+1
      · subst l
        exact (h.active_iff (by omega) hl hc ht).mp (hr _ (by omega) hl)
      · exact ht l (by omega) hl
  · intro ha l hl hlu
    exact (h.active_iff (by omega) hlu hc (fun k hk hu => ha k (by omega) hu)).mpr (ha l hl hlu)

theorem stage (b : ℕ) (u : ℕ → A) : Vanish P n M b u ↔ Columns P n b u := by
  refine ⟨?_,fun h' => h.cols_suffice h'⟩
  induction b with
  | zero => simp [Columns]
  | succ b ih =>
    intro hv
    have hc := ih (fun l hl => (pow_dvd_pow P.ξ (show min b l ≤ min (b+1) l by omega)).trans
      (hv l hl))
    intro l hl
    by_cases he : l ≤ b
    · simpa only [min_eq_right he, min_eq_right (show l ≤ b+1 by omega)] using hc l hl
    have ha := (h.earlier le_rfl (by omega : b ≤ n) hc).mp (fun k hk hu =>
      by simpa only [min_eq_left (show b+1 ≤ k by omega)] using hv k hu)
    rw [min_eq_left (by omega : b+1 ≤ l)]
    exact ha l (by omega) hl

theorem before (hb : b < i) (hi : i ≤ n) :
    Before P n M b i u ↔ Columns P n b u ∧ Above P n b i u := by
  rw [Before,h.stage]
  exact and_congr_right (fun hc => h.earlier hb.le hi hc)

theorem final_kernel (u : ℕ → A) :
    (∀ i ≤ n, P.ξ^i ∣ applyRow n M i u) ↔ (∀ i ≤ n, P.ξ^i ∣ u i) := by
  have e (v : ℕ → A) :
      (∀ i ≤ n, P.ξ^(min n i) ∣ v i) ↔ (∀ i ≤ n, P.ξ^i ∣ v i) := by
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [min_eq_right hi]))
  exact (e (fun i => applyRow n M i u)).symm.trans ((h.stage n u).trans (e u))

end Tri
end
end Global366.SymStep
#print axioms Global366.SymStep.Tri.stage
#print axioms Global366.SymStep.Tri.before
#print axioms Global366.SymStep.Tri.final_kernel
