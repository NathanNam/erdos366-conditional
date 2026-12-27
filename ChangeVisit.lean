import ChangePath
/-! Lists realizing a block in decreasing row order, or a full
list in increasing order. The prices are actual row minima. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open Rows
variable {n : ℕ} (B : Rows F (Fin 8 × Fin (n+1)) m)
variable (a : Fin 8 → ℕ) (i : Fin 8)

theorem first_inc (b l : ℕ) (hb : b < l) (hl : l ≤ n) :
    Rows.inc (firstCount a i b l) (i,(⟨l,by omega⟩ : Fin (n+1))) =
      firstCount a i b (max b (l-1)) := by
  funext r
  rcases r with ⟨j,r⟩
  by_cases hj : j=i
  · subst j
    simp only [Rows.inc,firstCount,Prod.mk.injEq,Fin.ext_iff,eq_self,true_and,ite_true]
    split_ifs <;> omega
  · simp [Rows.inc,firstCount,hj]

theorem group_path (b : ℕ) (f : ℕ → ℝ)
    (h : ∀ l : Fin (n+1), b < l.val →
      f l.val = B.discount (i,l) * sInf (B.values (firstCount a i b l.val) (i,l)))
    (t : ℕ) (ht : t ≤ n+1) :
    B.Path (firstCount a i b (max b (t-1))) (firstCount a i b b)
      (∑ l ∈ range t, if b < l then f l else 0) := by
  induction t with
  | zero =>
    simp only [Nat.zero_sub,max_eq_left (Nat.zero_le b),range_zero,sum_empty]
    exact Path.empty ..
  | succ t ih =>
    rw [sum_range_succ,Nat.add_sub_cancel]
    by_cases hb : b < t
    · have e := Path.one B (firstCount a i b t) (i,⟨t,by omega⟩)
      rw [first_inc a i b t hb (by omega)] at e
      rw [max_eq_right hb.le,ite_eq_left hb,add_comm _ (f t),h ⟨t,by omega⟩ hb]
      exact e.trans (ih (by omega))
    · rw [ite_eq_right hb,add_zero,max_eq_left (by omega : t ≤ b)]
      simpa only [max_eq_left (by omega : t-1 ≤ b)] using ih (by omega)

theorem block_path (f : ℕ → ℕ → ℝ)
    (h : ∀ b, ∀ l : Fin (n+1), b < l.val →
      f b l.val = B.discount (i,l) * sInf (B.values (firstCount a i b l.val) (i,l)))
    (t : ℕ) (ht : t ≤ n) :
    B.Path (target n a 0) (firstCount a i t n)
      (∑ b ∈ range t, ∑ l ∈ range (n+1), if b < l then f b l else 0) := by
  induction t with
  | zero =>
    have e : firstCount (n:=n) a i 0 n = target n a 0 := by
      funext r
      have hr := r.2.isLt
      simp [target,firstCount,show ¬ n < r.2.val by omega]
    rw [e,range_zero,sum_empty]
    exact Path.empty ..
  | succ b ih =>
    have e := group_path B a i b (f b) (h b) (n+1) le_rfl
    have eq : firstCount (n:=n) a i b b = firstCount a i (b+1) n := by
      funext r
      have hr := r.2.isLt
      unfold firstCount
      split_ifs <;> omega
    rw [Nat.add_sub_cancel,max_eq_right (by omega : b ≤ n),eq] at e
    rw [sum_range_succ]
    exact (ih (by omega)).trans e

theorem block_done (n : ℕ) : firstCount (n:=n) a i n n = target n (Chart.bump a i) 0 := by
  funext r
  have hr := r.2.isLt
  simp only [firstCount,target,Chart.bump,Pi.zero_apply,add_zero,mul_add,
    min_eq_right (by omega : r.2.val ≤ n)]
  split_ifs <;> omega

theorem tail_inc (k : Fin 8 → ℕ) (l : Fin (n+1)) :
    Rows.inc (tailCount a k i l.val) (i,l) = tailCount a k i (l.val+1) := by
  funext r
  rcases r with ⟨j,r⟩
  by_cases hj : j=i
  · subst j
    simp only [Rows.inc,tailCount,Prod.mk.injEq,Fin.ext_iff,eq_self,true_and]
    split_ifs <;> omega
  · simp [Rows.inc,tailCount,hj]

theorem tail_path (k : Fin 8 → ℕ) (f : Fin (n+1) → ℝ)
    (h : ∀ l, f l = B.discount (i,l) * sInf (B.values (tailCount a k i l.val) (i,l))) :
    B.Path (target n a k) (target n a (TailChart.bump k i)) (∑ l, f l) := by
  let g (t : ℕ) := if ht : t < n+1 then f ⟨t,ht⟩ else 0
  have hstep (t : ℕ) (ht : t ≤ n+1) :
      B.Path (target n a k) (tailCount a k i t) (∑ r ∈ range t, g r) := by
    induction t with
    | zero =>
      have e : tailCount (n:=n) a k i 0 = target n a k := by funext r; simp [tailCount,target]
      rw [e,range_zero,sum_empty]
      exact Path.empty ..
    | succ t ih =>
      let l : Fin (n+1) := ⟨t,by omega⟩
      have e := Path.one B (tailCount a k i l.val) (i,l)
      rw [tail_inc,← h l] at e
      rw [sum_range_succ,show g t = f l by simp only [g,dite_eq_left (show t < n+1 from l.isLt)]; rfl]
      exact (ih (by omega)).trans e
  have e : tailCount (n:=n) a k i (n+1) = target n a (TailChart.bump k i) := by
    funext r
    simp [tailCount,target,TailChart.bump,r.2.isLt,add_assoc]
  have z := hstep _ le_rfl
  rw [e,← Fin.sum_univ_eq_sum_range g] at z
  have hg (r : Fin (n+1)) : g r.val = f r := by simp only [g,dite_eq_left r.isLt]
  simp_rw [hg] at z
  exact z

end
end Global366.Change

#print axioms Global366.Change.block_path
#print axioms Global366.Change.tail_path
