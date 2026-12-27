import BriefIndex

/-! Contact of the cutoff and a dilation on every half-open unit cell.
At the left endpoint the integer quotient is exact, also when q divides j. -/
namespace Global366.Fixed
open PrimeTrace
set_option autoImplicit false

theorem cut_div_cell (q j : ℕ) (u : ℝ) (hq : 1 ≤ q) (hj : 1 ≤ j) (hj' : j < 192)
    (hl : (j:ℝ) ≤ u) (hr : u < (j:ℝ)+1) :
    Trace.cut 192 (u / q) = (d (j/q) : ℤ) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := zero_lt_one.trans_le hq'
  have hu : 0 < u := lt_of_lt_of_le (by exact_mod_cast (show 0 < j from hj)) hl
  have hu' : u < 192 := hr.trans_le (by exact_mod_cast (show j+1 ≤ 192 from hj'))
  have h : 0 < u / q ∧ u / q < 192 :=
    ⟨div_pos hu hp, (div_le_self hu.le hq').trans_lt hu'⟩
  have hf : ⌊u / q⌋ = ((j / q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff,Int.cast_natCast,le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor
    · exact le_trans (by exact_mod_cast Nat.div_mul_le_self j q) hl
    · apply hr.trans_le
      exact_mod_cast (show j+1 ≤ (j/q+1)*q from
        (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (j/q)))
  rw [Trace.cut,ite_eq_left h,Trace.raw_table,hf,d_eq_level,Trace.level]

theorem cut_cell (j : ℕ) (u : ℝ) (hj : 1 ≤ j) (hj' : j < 192)
    (hl : (j:ℝ) ≤ u) (hr : u < (j:ℝ)+1) :
    Trace.cut 192 u = (d j : ℤ) := by
  simpa using cut_div_cell 1 j u le_rfl hj hj' hl hr

theorem d_div_zero (j q : ℕ) (h : j < q) : d (j/q) = 0 := by
  simp [Nat.div_eq_of_lt h,d]

theorem cut_mul_cut_div_zero (q : ℕ) (u : ℝ) (hq : 192 ≤ q) (hu : 0 < u) :
    Trace.cut 192 u * Trace.cut 192 (u / q) = 0 := by
  by_cases h : u < 192
  · have hq' : (192:ℝ) ≤ q := by exact_mod_cast hq
    have hlt : u / q < 1 := (div_lt_one (hu.trans_le (h.le.trans hq'))).mpr (h.trans_le hq')
    have hz : Trace.cut 192 (u / q) = 0 := by
      by_contra hn
      exact hlt.not_ge (Trace.cut_support hn).1
    rw [hz,mul_zero]
  · simp [Trace.cut,h]

end Global366.Fixed
#print axioms Global366.Fixed.cut_div_cell
#print axioms Global366.Fixed.cut_cell
#print axioms Global366.Fixed.d_div_zero
#print axioms Global366.Fixed.cut_mul_cut_div_zero
