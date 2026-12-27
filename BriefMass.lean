import BriefRound
import BriefLog
import BriefPrime

/-! Negative contributions to four times W. Round down before subtracting. -/
namespace Global366.Fixed
open Finset Real PrimeTrace
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def G : ℝ := eulerMascheroniConstant + log (2*π)
def massTerm (j : ℕ) : ℝ := (d j:ℝ)^2 / ((j:ℝ)*(j+1))
def S : ℝ := ∑ i ∈ range 191, massTerm (i+1)
def massU (i : ℕ) : Pair :=
  upper 0 (10^10 * d (i+1)^2) ((i+1)*(i+1+1))

theorem mass_test : (total massU 191).1 + 1109009 * 10^14 ≤ (total massU 191).2 := by
  decide +kernel

theorem mass_bound : 1.109009 ≤ S := by
  have h : -S ≤ read (total massU 191) := by
    rw [S,← sum_neg_distrib]
    apply total_le
    intro i _
    apply le_trans _ (upper_le 0 (10^10 * d (i+1)^2) _ (by positivity))
    simp only [massTerm,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.cast_pow,
      Nat.cast_ofNat]
    apply le_of_eq
    ring
  have he : ((total massU 191).1:ℝ) + 1109009 * 10^14 ≤ ((total massU 191).2:ℝ) := by
    exact_mod_cast mass_test
  rw [read] at h
  linarith only [he,h]

theorem GS_bound : 5.35651 ≤ 2*G*S := by
  have hg : 2.415 ≤ G := Spectral93.gamma0
  have hs := mass_bound
  linarith only [mul_le_mul hg hs (by norm_num) (by linarith only [hg])]

theorem prime_test : 384660 * 10^15 ≤ lower LogTable.lo := by decide +kernel

theorem prime_bound : 3.84660 ≤ cost (fun p => log p) := by
  apply le_trans _ (lower_bound LogTable.lo (fun n hn hu => (LogTable.bounds n hn hu).1))
  have ht : (384660:ℝ) * 10^15 ≤ lower LogTable.lo := by exact_mod_cast prime_test
  linarith only [ht]

end
end Global366.Fixed
#print axioms Global366.Fixed.GS_bound
#print axioms Global366.Fixed.prime_bound
