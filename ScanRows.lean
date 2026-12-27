import ScanBox

/-! Exact intervals for the triples in the size scan above the weighted
cutoff. Each boundary certificate checks both sides of the endpoint,
and monotonicity supplies all intermediate and excluded values. -/
namespace Weighted93
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Clean (a : ℕ) := ¬ Nat.Full 2 (a-1) ∧ ¬ Nat.Full 2 (a+1)
def Clear (k lo hi : ℕ) := ∀ z : ℕ, lo ≤ z → z ≤ hi → Clean (k*z^5)

theorem scanWindow {k m lo hi z : ℕ}
    (ends : m*(lo-1)^16 ≤ 2^186 ∧ 2^186 < m*lo^16 ∧
      k*hi^5 ≤ 2^60 ∧ 2^60 < k*(hi+1)^5) :
    (k*z^5 ≤ 2^60 ∧ 2^186 < m*z^16) ↔ lo ≤ z ∧ z ≤ hi := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ends
  constructor
  · rintro ⟨ha,hw⟩
    constructor
    · by_contra! h
      have e := Nat.mul_le_mul_left m (Nat.pow_le_pow_left (by omega : z ≤ lo-1) 16)
      exact hw.not_ge (e.trans h₀)
    · by_contra! h
      have e := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega : hi+1 ≤ z) 5)
      exact h₃.not_ge (e.trans ha)
  · rintro ⟨hl,hu⟩
    exact ⟨(Nat.mul_le_mul_left k (Nat.pow_le_pow_left hu 5)).trans h₂,
      h₁.trans_le (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hl 16))⟩

private theorem applyRow {k m lo hi z : ℕ}
    (ha : k*z^5 ≤ 2^60) (hw : 2^186 < m*z^16) (row : Clear k lo hi)
    (ends : m*(lo-1)^16 ≤ 2^186 ∧ 2^186 < m*lo^16 ∧
      k*hi^5 ≤ 2^60 ∧ 2^60 < k*(hi+1)^5) : Clean (k*z^5) := by
  obtain ⟨hl,hu⟩ := (scanWindow ends).mp ⟨ha,hw⟩
  exact row z hl hu

theorem scanRows
    (r1 : Clear 1 3159 4096)
    (r2 : Clear 16 1962 2352)
    (r3 : Clear 81 1485 1700)
    (r4 : Clear 256 1218 1351)
    (r5 : Clear 625 1045 1130)
    (r6 : Clear 1296 922 976)
    (r7 : Clear 2401 829 863)
    (r8 : Clear 4096 757 776)
    (r9 : Clear 6561 698 706)
    (r10 : Clear 10000 649 649)
    (r11 : Clear 8 2436 2702)
    (r12 : Clear 128 1513 1552)
    (r13 : Clear 27 2092 2118)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : x^3*y^4*z^5 ≤ 2^60) (hw : 2^186 < x^6*y^11*z^16) :
    Clean (x^3*y^4*z^5) := by
  rcases scanBoxCases hx hy hz ha hw with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,rfl⟩
  · interval_cases y
    · exact applyRow ha hw r1 (by decide +kernel)
    · exact applyRow ha hw r2 (by decide +kernel)
    · exact applyRow ha hw r3 (by decide +kernel)
    · exact applyRow ha hw r4 (by decide +kernel)
    · exact applyRow ha hw r5 (by decide +kernel)
    · exact applyRow ha hw r6 (by decide +kernel)
    · exact applyRow ha hw r7 (by decide +kernel)
    · exact applyRow ha hw r8 (by decide +kernel)
    · exact applyRow ha hw r9 (by decide +kernel)
    · exact applyRow ha hw r10 (by decide +kernel)
  · interval_cases y
    · exact applyRow ha hw r11 (by decide +kernel)
    · exact applyRow ha hw r12 (by decide +kernel)
  · exact applyRow ha hw r13 (by decide +kernel)

end Weighted93
#print axioms Weighted93.scanWindow
#print axioms Weighted93.scanRows
