import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Degree n substitution on homogeneous binary forms.  The row order is
X^i Y^(n-i) and the column order is X^l Y^(n-l).  Setting Y = 1 identifies
a homogeneous row with its ordinary polynomial in X. -/
namespace Global366.SymStep
open Finset Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {R : Type*} [CommRing R]

/-- The h first-row and k second-row choices contributing an X
must satisfy h+k=l.  The remaining i-h first-row factors are b. -/
def entry (n i l : ℕ) (a b c d : R) : R :=
  ∑ h ∈ range (i+1), ∑ k ∈ range (n-i+1),
    if l = h+k then (a^h*b^(i-h)*i.choose h) * (c^k*d^(n-i-k)*(n-i).choose k) else 0

theorem entry_dvd {ξ b : R} (n i l : ℕ) (a c d : R) (hb : ξ ∣ b) :
    ξ^(i-l) ∣ entry n i l a b c d := by
  unfold entry
  refine dvd_sum fun h _ => dvd_sum fun k _ => ?_
  split
  next he =>
    have hpow : ξ^(i-l) ∣ b^(i-h) :=
      (pow_dvd_pow ξ (show i-l ≤ i-h by omega)).trans (pow_dvd_pow_of_dvd hb _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _) _
  next => exact dvd_zero _

theorem entry_diag (n i : ℕ) (a c d : R) :
    entry n i i a 0 c d = a^i*d^(n-i) := by
  unfold entry
  rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
    · simp
    · intro k _ hk
      exact ite_eq_right (show ¬ i = i+k by omega)
  · intro h hh hne
    have hh' := mem_range.mp hh
    apply sum_eq_zero
    intro k _
    simp [zero_pow (show i-h ≠ 0 by omega)]

theorem entry_triangular (n i l : ℕ) (a c d : R) (hil : l < i) :
    entry n i l a 0 c d = 0 := by
  have h := entry_dvd n i l a c d (dvd_refl (0:R))
  rwa [zero_pow (show i-l ≠ 0 by omega),zero_dvd_iff] at h

theorem entry_map {S : Type*} [CommRing S] (θ : R →+* S) (n i l : ℕ) (a b c d : R) :
    θ (entry n i l a b c d) = entry n i l (θ a) (θ b) (θ c) (θ d) := by
  simp only [entry,map_sum,apply_ite θ,map_zero,map_mul,map_pow,map_natCast]

/-- The formula defines the actual coefficients, including over rings
with zero divisors. The input degree condition i ≤ n is unnecessary
for this dehomogenized identity. -/
theorem coeff_entry (n i l : ℕ) (a b c d : R) :
    coeff ((C a * X + C b)^i * (C c * X + C d)^(n-i)) l = entry n i l a b c d := by
  rw [add_pow,add_pow,sum_mul_sum]
  simp only [finsetSum_coeff,entry]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  rw [← coeff_C_mul_X_pow]
  congr 1
  simp only [map_mul,map_pow,map_natCast,pow_add,mul_pow]
  ring_nf

/-- Removing a common scalar from the first input row removes its i-th
power from row i of the substitution. -/
theorem entry_scale_row (n i l : ℕ) (t a b c d : R) :
    entry n i l (t*a) (t*b) c d = t^i * entry n i l a b c d := by
  simp only [entry,mul_sum]
  refine sum_congr rfl fun h hh => sum_congr rfl fun k _ => ?_
  have hm : h + (i-h) = i := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hh))
  split
  · have ht : t^i = t^h * t^(i-h) := by rw [←pow_add,hm]
    rw [ht,mul_pow,mul_pow]
    ring
  · rw [mul_zero]

/-- Scaling the first column by t scales column l by t^l. -/
theorem entry_scale_col (n i l : ℕ) (t a b c d : R) :
    entry n i l (t*a) b (t*c) d = t^l * entry n i l a b c d := by
  simp only [entry,mul_sum]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  split
  next he =>
    rw [he,pow_add,mul_pow,mul_pow]
    ring
  next => rw [mul_zero]

theorem degree_two (a b c d : R) :
    entry 2 0 0 a b c d = d^2 ∧ entry 2 0 1 a b c d = 2*c*d ∧
    entry 2 0 2 a b c d = c^2 ∧ entry 2 1 0 a b c d = b*d ∧
    entry 2 1 1 a b c d = a*d+b*c ∧ entry 2 1 2 a b c d = a*c ∧
    entry 2 2 0 a b c d = b^2 ∧ entry 2 2 1 a b c d = 2*a*b ∧
    entry 2 2 2 a b c d = a^2 := by
  simp [entry,sum_range_succ,Nat.choose]
  (repeat' apply And.intro) <;> ring

end Global366.SymStep
#print axioms Global366.SymStep.entry_dvd
#print axioms Global366.SymStep.entry_diag
#print axioms Global366.SymStep.entry_triangular
#print axioms Global366.SymStep.entry_map
#print axioms Global366.SymStep.coeff_entry
#print axioms Global366.SymStep.entry_scale_row
#print axioms Global366.SymStep.entry_scale_col
#print axioms Global366.SymStep.degree_two
