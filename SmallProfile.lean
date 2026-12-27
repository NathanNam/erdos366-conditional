import PriceProfile
namespace Profile366
open Real Weighted93 Spectral93 Pivot93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def binaryW (m : ℕ) : Pair :=
  if m=4 then basic (3/2)
  else if m=5 then extra
  else if m=6 then second
  else basic ((m:ℝ)-4)

theorem binary_extra :
    (0.505+0.216)/2+0.1331625 ≤ (both (7/4) (1/2) extra + bonus extra.1 + bonus extra.2)/2 := by
  have h := scaled2 1 (by norm_num)
  simp only [one_mul] at h
  have b : bonus extra.1+bonus extra.2=2*0.1331625 := by
    norm_num [bonus,extra,min_def,max_def]
  rw [add_assoc, b]
  unfold both extra
  dsimp only
  rw [abs_of_nonneg (by norm_num),abs_of_nonneg (by norm_num)]
  linarith only [h.1,h.2]

theorem at_two (m : ℕ) (hm : m=0 ∨ 3≤m) : Weighted93.two m (binary m (binaryW m) second) := by
  rcases (show m=0 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ 7≤m by omega) with h|h|h|h|h|h
  · subst m;exact .inl ⟨rfl,by simp [binary,zero_rows.1];norm_num⟩
  · subst m;exact .inr (.inl ⟨rfl,by change (0.225:ℝ) ≤ twoEnvelope (1/2) (3/4);rw [zero_rows.2.1];norm_num⟩)
  · subst m
    refine .inr (.inr (.inl ⟨rfl,?_⟩))
    simp only [binary,binaryW,show (4:ℕ)≠0 by decide,show (4:ℕ)≠3 by decide, ite_false,ite_true]
    linarith only [base_pair (c:=3/2) (d:=1) (by norm_num) (by norm_num)]
  · subst m
    exact .inr (.inr (.inr (.inl ⟨rfl, binary_extra⟩)))
  · subst m
    refine .inr (.inr (.inr (.inr (.inl ⟨rfl,?_⟩))))
    change _ ≤ both 2 1 second/2
    linarith only [pair_bound]
  · refine .inr (.inr (.inr (.inr (.inr ⟨h,?_⟩))))
    have h7 : 7 ≤ (m:ℝ) := by exact_mod_cast h
    simp only [binary,binaryW,ite_eq_right (show m≠0 by omega),ite_eq_right (show m≠3 by omega),
      ite_eq_right (show m≠4 by omega),ite_eq_right (show m≠5 by omega),ite_eq_right (show m≠6 by omega)]
    linarith only [base_pair (c:=(m:ℝ)-4) (d:=(m:ℝ)-5) (by linarith) (by linarith),pair_bound]

def ternaryW (m : ℕ) : Pair :=
  if m=3 then (19/50,6451/10000)
  else if m=4 then (5023/5000,(basic (7/2)).2)
  else ((basic ((m:ℝ)-3/2)).1,(basic ((m:ℝ)-1/2)).2)

theorem at_three (m r : ℕ) (hm : m=0 ∨ 3≤m) :
    Weighted93.three m (ternary m r (ternaryW m)) := by
  have loss := zero_rows.2.2.2.1
  have unit := zero_rows.2.2.1
  rcases (show m=0 ∨ m=3 ∨ m=4 ∨ 5≤m by omega) with h|h|h|h
  · subst m
    refine .inl ⟨rfl,?_⟩
    by_cases hr : r=0
    · rw [ternary,ite_eq_left rfl,ite_eq_left hr,zero_rows.2.2.2.2.2];norm_num
    rw [ternary,ite_eq_left rfl,ite_eq_right hr,unit];norm_num
  · subst m
    refine .inr (.inl ⟨rfl,?_⟩)
    have h1 := (scaled4 1 (by norm_num)).1
    have h2 := (scaled5 1 (by norm_num)).2
    norm_num [ternary,ternaryW,loss] at h1 h2 ⊢
    linarith only [h1,h2]
  · subst m
    refine .inr (.inr (.inl ⟨rfl,?_⟩))
    have h1 := (scaled5 1 (by norm_num)).1
    have h2 := long_base (c:=7/2) (d:=5/2) (by norm_num) (by norm_num)
    norm_num [ternary,ternaryW,loss] at h1 h2 ⊢
    linarith only [h1,h2]
  · refine .inr (.inr (.inr ⟨h,?_⟩))
    have mh : 5≤(m:ℝ) := by exact_mod_cast h
    simp only [ternary,ternaryW, ite_eq_right (show m≠0 by omega),ite_eq_right (show m≠3 by omega),
      ite_eq_right (show m≠4 by omega),loss]
    linarith only [short_base (c:=(m:ℝ)-3/2) (d:=(m:ℝ)-5/2) (by linarith) (by linarith),
      long_base (c:=(m:ℝ)-1/2) (d:=(m:ℝ)-3/2) (by linarith) (by linarith)]

end
end Profile366
#print axioms Profile366.at_two
#print axioms Profile366.at_three
