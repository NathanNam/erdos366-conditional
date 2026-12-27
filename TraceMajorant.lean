import SlotProfile

/-! Two unshifted carries for the fixed order profile. The frequency
variable is u and the reciprocal profile is orderAt (1/u). -/
namespace Global366.Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def carry (U V u : ℝ) : ℤ := ⌊(U+V)*u⌋ - ⌊U*u⌋ - ⌊V*u⌋
def first (u : ℝ) : ℤ := carry (1/2) (1/2) u
def second (u : ℝ) : ℤ := carry (1/3) (1/6) u
def raw (u : ℝ) : ℤ := first u + second u
def cut (X u : ℝ) : ℤ := if 0 < u ∧ u < X then raw u else 0

theorem carry_binary (U V u : ℝ) : carry U V u = 0 ∨ carry U V u = 1 := by
  have h : 0 ≤ carry U V u ∧ carry U V u < 2 := by
    rw [carry,add_mul]
    constructor
    · have h := Int.le_floor.mpr
        (show (↑(⌊U*u⌋ + ⌊V*u⌋) : ℝ) ≤ U*u + V*u by
          rw [Int.cast_add]
          exact add_le_add (Int.floor_le _) (Int.floor_le _))
      omega
    · have h := Int.floor_lt.mpr
        (show U*u+V*u < (↑(⌊U*u⌋ + ⌊V*u⌋ + 2) : ℝ) by
          push_cast
          linarith only [Int.lt_floor_add_one (U*u), Int.lt_floor_add_one (V*u)])
      omega
  omega

theorem raw_eq (u : ℝ) : raw u = ⌊u⌋ - ⌊u/2⌋ - ⌊u/3⌋ - ⌊u/6⌋ := by
  unfold raw first second carry
  rw [show ((1:ℝ)/2+1/2)*u=u by ring,
    show ((1:ℝ)/3+1/6)*u=u/2 by ring,
    show ((1:ℝ)/2)*u=u/2 by ring,
    show ((1:ℝ)/3)*u=u/3 by ring,
    show ((1:ℝ)/6)*u=u/6 by ring]
  ring

private theorem floor_bounds (u : ℝ) (m : ℤ) (hm : 0 < m) :
    m * ⌊u/m⌋ ≤ ⌊u⌋ ∧ ⌊u⌋ < m * (⌊u/m⌋ + 1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [Int.le_floor,Int.floor_lt]
  push_cast
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Int.floor_le _)
  · rw [mul_comm]
    exact (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)

/-- On successive unit intervals the values repeat 0,1,1,1,1,2. -/
theorem raw_table (u : ℝ) :
    raw u = if ⌊u⌋ % 6 = 0 then 0 else if ⌊u⌋ % 6 = 5 then 2 else 1 := by
  have h2 := floor_bounds u 2 (by decide)
  have h3 := floor_bounds u 3 (by decide)
  have h6 := floor_bounds u 6 (by decide)
  norm_num only [Int.cast_ofNat] at h2 h3 h6
  rw [raw_eq]
  split_ifs <;> omega

theorem cut_bounds (X u : ℝ) : 0 ≤ cut X u ∧ cut X u ≤ 2 := by
  rw [cut,raw_table]
  split_ifs <;> decide

theorem cut_support {u X : ℝ} (h : cut X u ≠ 0) : 1 ≤ u ∧ u < X := by
  by_cases ht : 0 < u ∧ u < X
  · refine ⟨?_,ht.2⟩
    by_contra! hu
    have hf : ⌊u⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num; exact ⟨ht.1.le,hu⟩)
    simp [cut,ht,raw_table,hf] at h
  · simp [cut,ht] at h

def level (j : ℤ) : ℤ := if j % 6 = 0 then 0 else if j % 6 = 5 then 2 else 1

/-- Finite sum on clipped half-open unit intervals, including the empty
last interval when the cutoff is an integer. -/
theorem partition (X u : ℝ) :
    cut X u = ∑ j ∈ Finset.Icc (1:ℤ) ⌊X⌋,
      if (j:ℝ) ≤ u ∧ u < (j:ℝ)+1 ∧ u < X then level j else 0 := by
  by_cases hm : ⌊u⌋ ∈ Finset.Icc (1:ℤ) ⌊X⌋
  · obtain ⟨h1,_⟩ := Finset.mem_Icc.mp hm
    have hu : 0 < u := by
      have h : (1:ℝ) ≤ u := by simpa using (Int.le_floor.mp h1)
      linarith
    rw [Finset.sum_eq_single_of_mem ⌊u⌋ hm]
    · simp only [cut,hu,Int.floor_le,Int.lt_floor_add_one,true_and,raw_table,level]
    · intro j _ hj
      apply ite_eq_right
      intro h
      exact hj (Int.floor_eq_iff.mpr ⟨h.1,h.2.1⟩).symm
  · have hz : cut X u = 0 := by
      by_contra h
      obtain ⟨h1,h2⟩ := cut_support h
      exact hm (Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using h1),Int.floor_mono h2.le⟩)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro h
    apply hm
    rw [show ⌊u⌋ = j from Int.floor_eq_iff.mpr ⟨h.1,h.2.1⟩]
    exact hj

theorem cut_eq_one {u X : ℝ} (hX : 5 ≤ X) (hu : 1 ≤ u) (hu' : u < 5) :
    cut X u = 1 := by
  have hlo : (1:ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using hu)
  have hup : ⌊u⌋ < (5:ℤ) := Int.floor_lt.mpr (by simpa using hu')
  rw [cut,ite_eq_left (show 0 < u ∧ u < X by constructor <;> linarith),raw_table]
  split_ifs <;> omega

theorem order_support {u : ℝ} (hu : 0 < u) :
    orderAt (1/u) ≠ 0 ↔ 1 ≤ u ∧ u < 5 := by
  have h : 1/u ≤ 1/5 ↔ 5 ≤ u := by rw [div_le_div_iff₀ hu (by norm_num)]; simp
  have h' : 1/u ≤ 1 ↔ 1 ≤ u := by rw [div_le_iff₀ hu]; simp
  unfold orderAt
  split_ifs <;> norm_num <;> grind

theorem order_le_twice {u X : ℝ} (hX : 5 ≤ X) (hu : 0 < u) :
    (orderAt (1/u):ℤ) ≤ 2 * cut X u := by
  by_cases h : orderAt (1/u) = 0
  · rw [h,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (cut_bounds X u).1
  obtain ⟨h1,h5⟩ := (order_support hu).mp h
  rw [cut_eq_one hX h1 h5]
  unfold orderAt
  split_ifs <;> norm_num

theorem majorant {u X : ℝ} (hX : 5 ≤ X) (hu : 0 < u) :
    (orderAt (1/u):ℝ) / 2 ≤ cut X u := by
  have h : (orderAt (1/u):ℝ) ≤ 2 * cut X u := by exact_mod_cast order_le_twice hX hu
  linarith only [h]

end
end Global366.Trace

#print axioms Global366.Trace.carry_binary
#print axioms Global366.Trace.raw_table
#print axioms Global366.Trace.cut_bounds
#print axioms Global366.Trace.cut_support
#print axioms Global366.Trace.partition
#print axioms Global366.Trace.cut_eq_one
#print axioms Global366.Trace.order_support
#print axioms Global366.Trace.majorant
