import BriefArch
import BriefPrime

/-! The real and prime contributions use the same step function.
The final jump is at the cutoff itself. -/
namespace Global366.Fixed
open PrimeTrace
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem pos_strictMono : StrictMono pos := by
  intro i k hik
  unfold pos
  split_ifs <;> omega

theorem pos_injOn : Set.InjOn pos (↑(Finset.range 96) : Set ℕ) :=
  pos_strictMono.injective.injOn

private theorem adjacent (i : ℕ) :
    d (pos i) = (if i % 3 = 0 then 1 else if i % 3 = 1 then 2 else 0) ∧
    d (pos i - 1) = (if i % 3 = 0 then 0 else if i % 3 = 1 then 1 else 2) := by
  unfold pos d
  split_ifs <;> omega

theorem jump_eq (i : ℕ) :
    jump i = (d (pos i) : ℝ) - (d (pos i - 1) : ℝ) := by
  obtain ⟨hn,hp⟩ := adjacent i
  rw [hn,hp]
  simp only [jump,weight,fall,beq_iff_eq]
  split_ifs <;> first | omega | norm_num

theorem sqJump_eq (i : ℕ) :
    sqJump i = (d (pos i) : ℝ)^2 - (d (pos i - 1) : ℝ)^2 := by
  obtain ⟨hn,hp⟩ := adjacent i
  rw [hn,hp]
  simp only [sqJump,sqWeight,fall,beq_iff_eq]
  split_ifs <;> first | omega | norm_num

theorem pos_complete (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 192) (hne : d j ≠ d (j-1)) :
    ∃ i < 96, pos i = j := by
  have hr : j % 6 = 1 ∨ j % 6 = 5 ∨ j % 6 = 0 := by
    unfold d at hne
    split_ifs at hne <;> omega
  rcases hr with hr | hr | hr
  · refine ⟨3*((j-1)/6),by omega,?_⟩
    unfold pos
    split_ifs <;> omega
  · refine ⟨3*((j-1)/6)+1,by omega,?_⟩
    unfold pos
    split_ifs <;> omega
  · refine ⟨3*((j-1)/6)+2,by omega,?_⟩
    unfold pos
    split_ifs <;> omega

theorem pos_changes (i : ℕ) : d (pos i) ≠ d (pos i - 1) := by
  obtain ⟨hn,hp⟩ := adjacent i
  rw [hn,hp]
  split_ifs <;> decide

/-- Includes both endpoints. At 192 the cutoff vanishes, as does the periodic level. -/
theorem cut_nat (j : ℕ) (hu : j ≤ 192) : Trace.cut 192 j = (d j : ℤ) := by
  by_cases hz : j = 0
  · simp [hz,Trace.cut,d]
  by_cases he : j = 192
  · norm_num [he,Trace.cut,d]
  have h : (0:ℝ) < j ∧ (j:ℝ) < 192 := by exact_mod_cast (show 0 < j ∧ j < 192 by omega)
  rw [Trace.cut,ite_eq_left h,Trace.raw_table,d_eq_level,Trace.level,Int.floor_natCast]

end Global366.Fixed

#print axioms Global366.Fixed.pos_strictMono
#print axioms Global366.Fixed.pos_injOn
#print axioms Global366.Fixed.jump_eq
#print axioms Global366.Fixed.sqJump_eq
#print axioms Global366.Fixed.pos_complete
#print axioms Global366.Fixed.pos_changes
#print axioms Global366.Fixed.cut_nat
