import BriefRound

/-! Evaluate the log part of four times the real scalar form including
the BR term. Indices 0 through 95 enumerate the nonzero jumps in order.
For a pair j,k the log arguments are |j-k|, j+k and max(j,k). -/
namespace Global366.Fixed
open Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def pos (i : ℕ) := 6*(i/3) + (if i%3 = 0 then 1 else if i%3 = 1 then 5 else 6)
def fall (i : ℕ) : Bool := i % 3 == 2
def weight (i : ℕ) := if fall i then 2 else 1
def sqWeight (i : ℕ) := if fall i then 4 else if i%3 = 0 then 1 else 3
def jump (i : ℕ) : ℝ := if fall i then -(weight i : ℝ) else weight i
def sqJump (i : ℕ) : ℝ := if fall i then -(sqWeight i : ℝ) else sqWeight i
def dist (j k : ℕ) := (j-k) + (k-j)

theorem pos_bounds (i : ℕ) (hi : i < 96) : 0 < pos i ∧ pos i ≤ 192 := by
  unfold pos
  split_ifs <;> omega

def kernel (j k : ℕ) : ℝ :=
  ((dist j k : ℝ) * log (dist j k) -
   (((j+k : ℕ):ℝ) * log ((j+k : ℕ):ℝ) +
      2 * (dist j k : ℝ) * log (max j k : ℕ))) / ((j*k : ℕ):ℝ)
def diag (i : ℕ) : ℝ := -(2 * sqJump i) * log (pos i) / pos i
def pair (i l : ℕ) : ℝ := jump i * jump l * kernel (pos i) (pos l)
def Z : ℝ := (∑ i ∈ range 96, diag i) + ∑ i ∈ range 96, ∑ l ∈ range 96, pair i l

def diagU (lo hi : ℕ → ℕ) (i : ℕ) : Pair :=
  if fall i then upper (2 * sqWeight i * hi (pos i)) 0 (pos i)
  else upper 0 (2 * sqWeight i * lo (pos i)) (pos i)
def termP (f : ℕ → ℕ) (j k : ℕ) := dist j k * f (dist j k)
def termN (f : ℕ → ℕ) (j k : ℕ) := (j+k)*f (j+k) + 2 * dist j k * f (max j k)
def pairU (lo hi : ℕ → ℕ) (i l : ℕ) : Pair :=
  let j := pos i
  let k := pos l
  let w := weight i * weight l
  if fall i = fall l then upper (w * termP hi j k) (w * termN lo j k) (j*k)
  else upper (w * termN hi j k) (w * termP lo j k) (j*k)
def archU (lo hi : ℕ → ℕ) : Pair :=
  plus (total (diagU lo hi) 96) (total (fun i => total (pairU lo hi i) 96) 96)

variable {lo hi : ℕ → ℕ}

theorem diag_le (h : Good lo hi) (i : ℕ) (hi' : i < 96) :
    diag i ≤ read (diagU lo hi i) := by
  obtain ⟨hp,hu⟩ := pos_bounds i hi'
  obtain ⟨hl,hh⟩ := h _ hp (by omega)
  unfold diag diagU sqJump
  split
  · apply le_trans _ (upper_le _ _ _ hp)
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (sqWeight i))]
  · apply le_trans _ (upper_le _ _ _ hp)
    apply div_le_div_of_nonneg_right _ (by positivity)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (sqWeight i))]

private theorem times_log (h : Good lo hi) (n : ℕ) (hn : n ≤ 384) :
    ((n * lo n : ℕ) : ℝ)/10^10 ≤ (n:ℝ)*log n ∧
    (n:ℝ)*log n ≤ ((n * hi n : ℕ) : ℝ)/10^10 := by
  by_cases hz : n = 0
  · simp [hz]
  obtain ⟨hl,hu⟩ := h n (by omega) hn
  push_cast
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hl (by positivity), mul_le_mul_of_nonneg_left hu (by positivity)⟩

private theorem pair_bounds (h : Good lo hi) (j k : ℕ) (hj : 0 < j) (hu : j ≤ 192)
    (hk : 0 < k) (hv : k ≤ 192) (w : ℕ) :
    (w:ℝ) * kernel j k ≤ read (upper (w * termP hi j k) (w * termN lo j k) (j*k)) ∧
    -(w:ℝ) * kernel j k ≤ read (upper (w * termN hi j k) (w * termP lo j k) (j*k)) := by
  obtain ⟨ha,hb⟩ := times_log h (dist j k) (by unfold dist; omega)
  obtain ⟨hc,hd⟩ := times_log h (j+k) (by omega)
  obtain ⟨he,hf⟩ := h (max j k) (by omega) (by omega)
  have hw := Nat.cast_nonneg (α:=ℝ) w
  have hd' := Nat.cast_nonneg (α:=ℝ) (dist j k)
  unfold kernel
  rw [← mul_div_assoc, ← mul_div_assoc]
  constructor
  · apply le_trans _ (upper_le _ _ _ (Nat.mul_pos hj hk))
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [termP,termN,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb hc ⊢
    linarith only [mul_le_mul_of_nonneg_left hb hw,mul_le_mul_of_nonneg_left hc hw,
      mul_le_mul_of_nonneg_left he (mul_nonneg hw hd')]
  · apply le_trans _ (upper_le _ _ _ (Nat.mul_pos hj hk))
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [termP,termN,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ha hd ⊢
    linarith only [mul_le_mul_of_nonneg_left ha hw,mul_le_mul_of_nonneg_left hd hw,
      mul_le_mul_of_nonneg_left hf (mul_nonneg hw hd')]

theorem pair_le (h : Good lo hi) (i l : ℕ) (hi' : i < 96) (hl : l < 96) :
    pair i l ≤ read (pairU lo hi i l) := by
  obtain ⟨hj,hu⟩ := pos_bounds i hi'
  obtain ⟨hk,hv⟩ := pos_bounds l hl
  obtain ⟨h1,h2⟩ := pair_bounds h _ _ hj hu hk hv (weight i * weight l)
  rw [Nat.cast_mul] at h1 h2
  rw [neg_mul] at h2
  cases ei : fall i <;> cases el : fall l <;>
    simp only [pair,pairU,jump,ei,el,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false,
      neg_mul,mul_neg,neg_neg] <;> assumption

theorem Z_le (h : Good lo hi) : Z ≤ read (archU lo hi) := by
  rw [Z,archU,read_plus]
  exact add_le_add (total_le (diag_le h)) (total_le (fun i hi' =>
    total_le (fun l hl => pair_le h i l hi' hl)))

end
end Global366.Fixed
#print axioms Global366.Fixed.Z_le
