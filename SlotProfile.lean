import SourceArch

/-! The slot pattern follows by evaluating the single reciprocal profile
at r, r/p, r/p², ... . The intervals are open on the left and closed on
the right, including the base domain (1/p,1]. -/
namespace Global366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def orderAt (r : ℝ) : ℕ :=
  if r ≤ 1/5 then 0 else if r ≤ 4/15 then 1 else if r ≤ 4/5 then 2
  else if r ≤ 1 then 1 else 0

def slots (p : Nat.Primes) (r : ℝ) :=
  (orderAt r,orderAt (r/p.val),orderAt (r/(p.val:ℝ)^2))

variable (p : Nat.Primes) {r : ℝ}

theorem no_later_slot (hr : r ≤ 1) {j : ℕ} (hj : 3 ≤ j) :
    orderAt (r/(p.val:ℝ)^j)=0 := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have h : (2:ℝ)^3 ≤ (p.val:ℝ)^j :=
    (pow_le_pow_left₀ (by norm_num) hp _).trans (pow_le_pow_right₀ (by linarith) hj)
  have hl : r / (p.val:ℝ)^j ≤ 1/5 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ite_eq_left hl

theorem no_earlier_slot (hr : 1/(p.val:ℝ)<r) {j : ℕ} (hj : 1 ≤ j) :
    orderAt (r*(p.val:ℝ)^j)=0 := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have h : 1 < r*(p.val:ℝ)^j := calc
    1 < r*p.val := (div_lt_iff₀ (by positivity)).mp hr
    _ ≤ r*(p.val:ℝ)^j := by
      have hr' : 0 ≤ r := le_trans (by positivity) hr.le
      have hb := pow_le_pow_right₀ (show (1:ℝ) ≤ p.val by linarith) hj
      rw [pow_one] at hb
      exact mul_le_mul_of_nonneg_left hb hr'
  unfold orderAt
  split_ifs <;> first | rfl | linarith

theorem slots_two (hp : p.val=2) (hr : 1/2<r) (hr' : r ≤ 1) :
    slots p r =
      if r ≤ 8/15 then (2,1,0) else if r ≤ 4/5 then (2,2,0) else (1,2,1) := by
  have h : orderAt r = if r ≤ 4/5 then 2 else 1 := by
    unfold orderAt
    split_ifs <;> first | rfl | linarith
  have i : orderAt (r/2) = if r ≤ 8/15 then 1 else 2 := by
    unfold orderAt
    split_ifs <;> first | rfl | linarith
  have j : orderAt (r/(2:ℝ)^2) = if r ≤ 4/5 then 0 else 1 := by
    unfold orderAt
    split_ifs <;> first | rfl | linarith
  unfold slots
  rw [hp,Nat.cast_ofNat,h,i,j]
  split_ifs <;> first | rfl | linarith

theorem slots_three (hp : p.val=3) (hr : 1/3<r) (hr' : r ≤ 1) :
    slots p r =
      if r ≤ 3/5 then (2,0,0) else if r ≤ 4/5 then (2,1,0) else (1,2,0) := by
  have h : orderAt r = if r ≤ 4/5 then 2 else 1 := by
    unfold orderAt
    split_ifs <;> first | rfl | linarith
  have i : orderAt (r/3) = if r ≤ 3/5 then 0 else if r ≤ 4/5 then 1 else 2 := by
    unfold orderAt
    split_ifs <;> first | rfl | linarith
  have j : orderAt (r/(3:ℝ)^2) = 0 := by
    unfold orderAt
    split_ifs <;> first | rfl | linarith
  unfold slots
  rw [hp,Nat.cast_ofNat,h,i,j]
  split_ifs <;> first | rfl | linarith

theorem slots_large (hp : 5 ≤ p.val) (hr : r ≤ 1) :
    slots p r = (orderAt r,0,0) := by
  have ap : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  have aq : (5:ℝ) ≤ (p.val:ℝ)^2 := by nlinarith
  have zero {q : ℝ} (hq : 5 ≤ q) : orderAt (r/q) = 0 := by
    have h : r/q ≤ 1/5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact ite_eq_left h
  rw [slots,zero ap,zero aq]

end
end Global366
#print axioms Global366.no_later_slot
#print axioms Global366.no_earlier_slot
#print axioms Global366.slots_two
#print axioms Global366.slots_three
#print axioms Global366.slots_large
