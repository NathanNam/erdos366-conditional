import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Weighted93
open Real Finset
noncomputable section
theorem log_sum {A : ℕ} (ha : 0 < A) {S : Finset ℕ}
    (hs : A.primeFactors ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (A.factorization p : ℝ)*log p = log A := by
  have h := Nat.prod_factorization_pow_eq_self ha.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at h
  have he : ∏ p ∈ S, p^(A.factorization p) = A := by
    exact (prod_subset (f:=fun p => p^A.factorization p) hs (by
        intro p hsp hn
        have hd : ¬ p ∣ A := fun e => hn (Nat.mem_primeFactors.mpr ⟨hp p hsp,e,ha.ne'⟩)
        simp only [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero])).symm.trans h
  have hc := congrArg (fun x : ℕ => log (x:ℝ)) he
  push_cast at hc
  rw [Real.log_prod (by
    intro p hsp
    have hpos := (hp p hsp).pos
    positivity)] at hc
  simp only [log_pow] at hc
  exact hc

theorem quartic_identity {K : Type*} [CommRing K] (t X : K) :
    (t^2-1)*(t^2-9)^3 - 64*(X^2-1)*t^6 =
      (t^4-8*X*t^3+18*t^2-27)*(t^4+8*X*t^3+18*t^2-27) := by ring

theorem derivative_identity {K : Type*} [CommRing K] (t X : K) :
    t*(4*t^3-24*X*t^2+36*t) - (t^2-9)^2 =
      3*(t^4-8*X*t^3+18*t^2-27) := by ring

set_option exponentiation.threshold 500 in
theorem log3 : log 3 ≤ 1.099 := by
  have h := log_le_log (by norm_num : (0:ℝ) < 3^253)
    (show (3:ℝ)^253 ≤ 2^401 by exact_mod_cast (by decide : (3:ℕ)^253 ≤ 2^401))
  rw [log_pow, log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_two_lt_d9]

def rate : ℝ := 0.7894 / 8


def slope : ℝ := rate - 1/12
def wt (m : ℕ) : ℕ := 2*m + 3*(m%3)
def price (m : ℕ) : ℝ := m/12 + slope * wt m / 2
def weight (a : ℕ) := ∏ p ∈ a.primeFactors, p ^ wt (a.factorization p)

theorem price_eq (m : ℕ) :
    price m = (m:ℝ) * rate + ((m%3:ℕ):ℝ) * (1.5*slope) := by
  unfold price wt slope
  push_cast
  ring
/-- A table of sufficient lower estimates for the contribution at 2.
The argument producing the table from the spectral pivots is external. -/
def two (m : ℕ) (z : ℝ) : Prop :=
  (m = 0 ∧ -0.09375 ≤ z) ∨
  (m = 3 ∧ 0.225 ≤ z) ∨
  (m = 4 ∧ 1.5 * (0.5400 + 0.2494) / 2 ≤ z) ∨
  (m = 5 ∧ (0.505 + 0.216) / 2 + 0.1331625 ≤ z) ∨
  (m = 6 ∧ (0.88 + 0.413) / 2 ≤ z) ∨
  (7 ≤ m ∧ (((m:ℝ)-4)*(0.54+0.2494) + 3*(0.88+0.413))/8 ≤ z)

def three (m : ℕ) (z : ℝ) : Prop :=
  (m = 0 ∧ -0.60 ≤ z) ∨
  (m = 3 ∧ (1+0.489+0.585)/8 - (3/4)*(11/15) ≤ z) ∨
  (m = 4 ∧ (1+1.263+3.5*0.2494)/8 - (3/4)*(11/15) ≤ z) ∨
  (5 ≤ m ∧ (1+((m:ℝ)-1.5)*0.54+((m:ℝ)-0.5)*0.2494)/8 - (3/4)*(11/15) ≤ z)


theorem two_bound {m : ℕ} {z : ℝ} (h : two m z) : price m - z ≤ 0.09375 := by
  rw [price_eq]
  unfold slope rate
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨_,h⟩
  all_goals try (norm_num; linarith)
  have hr : ((m%3:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show m%3 ≤ 2 by omega)
  linarith only [h,hr]

theorem three_bound {m : ℕ} {z : ℝ} (h : three m z) : price m - z ≤ 0.60 := by
  rw [price_eq]
  unfold slope rate
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨_,h⟩
  all_goals try (norm_num; linarith)
  have hr : ((m%3:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show m%3 ≤ 2 by omega)
  linarith only [h,hr]

def ordinary (m : ℕ) (z : ℝ) : Prop :=
  (m%3=0 ∧ (m:ℝ)*(0.5400+0.2494)/8 ≤ z) ∨
  (m%3=1 ∧ 4 ≤ m ∧ (m:ℝ)*(2.294+1.072)/32 ≤ z) ∨
  (m%3=2 ∧ 5 ≤ m ∧ (m:ℝ)*(2.943+1.396)/40 ≤ z)

theorem ordinary_bound {m : ℕ} {z : ℝ} (h : ordinary m z) : price m ≤ z := by
  rw [price_eq]
  unfold slope rate
  rcases h with ⟨hc,h⟩|⟨hc,hm,h⟩|⟨hc,hm,h⟩
  · rw [hc]; norm_num; linarith
  · have hx : 4 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [hc]; norm_num; linarith
  · have hx : 5 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [hc]; norm_num; linarith

theorem log_weight {a : ℕ} {S : Finset ℕ} (hs : a.primeFactors ⊆ S) :
    ∑ p ∈ S, (wt (a.factorization p) : ℝ) * log p = log (weight a) := by
  have he : ∏ p ∈ S, p^wt (a.factorization p) = weight a := by
    unfold weight
    symm
    apply prod_subset hs
    intro p _ h
    have hf : a.factorization p = 0 := by
      simpa only [Finsupp.mem_support_iff,not_not] using
        (show p ∉ a.factorization.support by simpa only [Nat.support_factorization] using h)
    simp [hf,wt]
  have hc := congrArg (fun x : ℕ => log (x:ℝ)) he
  push_cast at hc
  rw [← hc]
  rw [Real.log_prod (by
    intro p hsp
    by_cases hh : p = 0
    · subst p
      simp [wt]
    · positivity)]
  simp only [log_pow]
def Local (A : ℕ) (S : Finset ℕ) (g : ℕ → ℝ) : Prop :=
  two (A.factorization 2) (g 2) ∧ three (A.factorization 3) (g 3) ∧
  ∀ p ∈ S, 5 ≤ p → ordinary (A.factorization p) (g p)

theorem aggregate {A : ℕ} {S : Finset ℕ} {g : ℕ → ℝ}
    (ha : 0 < A) (hs : A.primeFactors ⊆ S) (hp : ∀ p ∈ S, Nat.Prime p)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (h : Local A S g) :
    log A / 12 + slope * log (weight A) / 2 - ∑ p ∈ S, g p * log p ≤ 0.09375*log 2 + 0.60*log 3 := by
  have hstep (p : ℕ) (hsp : p ∈ S) :
      price (A.factorization p) * log p - g p * log p ≤
      (if p = 2 then 0.09375 * log 2 else 0) + (if p = 3 then 0.60 * log 3 else 0) := by
    rw [← sub_mul]
    by_cases he : p = 2
    · subst p
      simpa using mul_le_mul_of_nonneg_right (two_bound h.1) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    by_cases he' : p = 3
    · subst p
      simpa using mul_le_mul_of_nonneg_right (three_bound h.2.1) (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    have hpr := hp p hsp
    have hfiv : 5 ≤ p := by
      have := hpr.two_le
      have hne : p ≠ 4 := by rintro rfl; exact absurd hpr (by decide)
      omega
    simp only [ite_eq_right he,ite_eq_right he',add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ordinary_bound (h.2.2 p hsp hfiv))) (log_natCast_nonneg _)
  have hv := Finset.sum_le_sum hstep
  have ht : ∑ p ∈ S, price (A.factorization p) * log p =
      log A / 12 + slope * log (weight A) / 2 := by
    rw [← log_sum ha hs hp, ← log_weight hs, Finset.mul_sum,
      div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold price
    ring
  rw [sum_sub_distrib,ht,sum_add_distrib] at hv
  simpa [h2,h3] using hv

/-- Explicit interface for the unformalized part of the argument. -/
def Estimates (A : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (g : ℕ → ℝ), A.primeFactors ⊆ S ∧ (∀ p ∈ S, Nat.Prime p) ∧
    2 ∈ S ∧ 3 ∈ S ∧ Local A S g ∧
    ∑ p ∈ S, g p * log p ≤ log A / 12 + log 2 / 2 + log 3 / 2 + 0.010 - 0.6435


theorem cutoff {A : ℕ} (ha : 0 < A) (h : Estimates A) : weight A < 2^186 := by
  obtain ⟨S,g,hs,hp,h2,h3,hl,hu⟩ := h
  have hh := aggregate ha hs hp h2 h3 hl
  unfold slope rate at hh
  by_contra! hA
  have h0 := log_le_log (by norm_num : (0:ℝ) < 2^186)
    (show (2:ℝ)^186 ≤ weight A by exact_mod_cast hA)
  rw [log_pow] at h0
  norm_num only [Nat.cast_ofNat] at h0
  linarith only [h0,hu,hh,log_two_gt_d9,log3]
end
end Weighted93
