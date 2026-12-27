import EnergyPresentation

/-! Common refinement of the three mark bands and the 191 trace cells.
Insert the two nonintegral mark endpoints 5/4 and 15/4 into the integer
frequency grid. All cell identities include their left endpoint. -/
namespace Global366.SlotEnergy
open GainLink.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def actualZ (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 then 5/4 else if m = 2 then 2
  else if m = 3 then 3 else if m = 4 then 15/4 else (m:ℝ)-1

theorem actualZ_tail {m : ℕ} (hm : 5 ≤ m) : actualZ m = (m:ℝ)-1 := by
  unfold actualZ
  split_ifs <;> first | rfl | omega

theorem actualZ_mono : StrictMono actualZ := by
  apply strictMono_nat_of_lt_succ
  intro m
  by_cases hm : 5 ≤ m
  · rw [actualZ_tail hm,actualZ_tail (by omega),Nat.cast_succ]
    linarith
  · interval_cases m <;> norm_num [actualZ]

def actualMesh : Mesh :=
  ⟨193,actualZ,8,by norm_num [actualZ],actualZ_mono.strictMonoOn _,
    by norm_num [actualZ]⟩

theorem actual_trace_cell {m : ℕ} (hm : m < 193) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 192 ∧
      Set.Ico (actualZ m) (actualZ (m+1)) ⊆ Set.Ico (j:ℝ) (j+1) := by
  by_cases h : 5 ≤ m
  · refine ⟨m-1, by omega, by omega, Set.Ico_subset_Ico ?_ ?_⟩
    · rw [actualZ_tail h,Nat.cast_sub (by omega),Nat.cast_one]
    · rw [actualZ_tail (by omega),Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_add]
      norm_num
  · interval_cases m
    · exact ⟨1,by decide,by decide,Set.Ico_subset_Ico (by norm_num [actualZ]) (by norm_num [actualZ])⟩
    · exact ⟨1,by decide,by decide,Set.Ico_subset_Ico (by norm_num [actualZ]) (by norm_num [actualZ])⟩
    · exact ⟨2,by decide,by decide,Set.Ico_subset_Ico (by norm_num [actualZ]) (by norm_num [actualZ])⟩
    · exact ⟨3,by decide,by decide,Set.Ico_subset_Ico (by norm_num [actualZ]) (by norm_num [actualZ])⟩
    · exact ⟨3,by decide,by decide,Set.Ico_subset_Ico (by norm_num [actualZ]) (by norm_num [actualZ])⟩

theorem actual_mark_cell {m : ℕ} (hm : m < 6) :
    ∃ j : ℕ, j < 3 ∧
      Set.Ico (actualZ m) (actualZ (m+1)) ⊆ Set.Ico (markGrid j) (markGrid (j+1)) := by
  interval_cases m
  · exact ⟨0,by decide,Set.Ico_subset_Ico (by norm_num [actualZ, markGrid]) (by norm_num [actualZ, markGrid])⟩
  · exact ⟨1,by decide,Set.Ico_subset_Ico (by norm_num [actualZ, markGrid]) (by norm_num [actualZ, markGrid])⟩
  · exact ⟨1,by decide,Set.Ico_subset_Ico (by norm_num [actualZ, markGrid]) (by norm_num [actualZ, markGrid])⟩
  · exact ⟨1,by decide,Set.Ico_subset_Ico (by norm_num [actualZ, markGrid]) (by norm_num [actualZ, markGrid])⟩
  · exact ⟨2,by decide,Set.Ico_subset_Ico (by norm_num [actualZ, markGrid]) (by norm_num [actualZ, markGrid])⟩
  · exact ⟨2,by decide,Set.Ico_subset_Ico (by norm_num [actualZ, markGrid]) (by norm_num [actualZ, markGrid])⟩

variable (K : Type) [Field K] [NumberField K]

theorem actual_trace_step : actualMesh.Step (common K) := by
  refine ⟨actualMesh.positive, actualMesh.increasing, ?_, ?_⟩
  · intro g m hm t ht
    obtain ⟨j,hj,hj',hs⟩ := actual_trace_cell hm
    have hz := hs (Set.left_mem_Ico.mpr (actualZ_mono (Nat.lt_succ_self m)))
    have hu := hs ht
    change (Trace.cut 192 t).toNat = (Trace.cut 192 (actualZ m)).toNat
    rw [Fixed.cut_cell j t hj hj' hu.1 hu.2, Fixed.cut_cell j _ hj hj' hz.1 hz.2]
  · intro g t _ ht
    have hn : t ∉ Set.Ico (1:ℝ) 192 := by norm_num [actualMesh,actualZ] at ht ⊢; exact ht
    exact_mod_cast (common_cast g t).trans (trace_zero hn)

theorem actual_mark_step : actualMesh.Step (mark K) := by
  refine ⟨actualMesh.positive, actualMesh.increasing, ?_, ?_⟩
  · intro g m _ t ht
    change t ∈ Set.Ico (actualZ m) (actualZ (m+1)) at ht
    by_cases hm : m < 6
    · obtain ⟨j,hj,hs⟩ := actual_mark_cell hm
      have hz := hs (Set.left_mem_Ico.mpr (actualZ_mono (Nat.lt_succ_self m)))
      exact ((mark_arch_profile K).on_cell g j hj t (hs ht)).trans
        ((mark_arch_profile K).on_cell g j hj (actualZ m) hz).symm
    · have hw : 5 ≤ actualZ m := by
        rw [← show actualZ 6 = 5 by norm_num [actualZ]]
        exact actualZ_mono.monotone (le_of_not_gt hm)
      have hz (z : ℝ) (h : 5 ≤ z) : mark K g z = 0 := by
        by_contra hn
        exact (not_lt.mpr h) (((Trace.order_support (by linarith : 0 < z)).mp hn).2)
      exact (hz t (hw.trans ht.1)).trans (hz _ hw).symm
  · intro g t hp ht
    by_contra hn
    have hs := (Trace.order_support hp).mp hn
    apply ht
    change t ∈ Set.Ico (actualZ 0) (actualZ 193)
    rw [show actualZ 0 = 1 by norm_num [actualZ], show actualZ 193 = 192 by norm_num [actualZ]]
    exact ⟨hs.1, hs.2.trans (by norm_num)⟩

variable {K}

theorem orders_step (n : ℕ) (i : Fin (n+1)) :
    actualMesh.Step (fun (_ : Aut K) u =>
      Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i.val) := by
  refine ⟨actualMesh.positive, actualMesh.increasing, ?_, ?_⟩
  · intro g m hm t ht
    exact congrArg₂ (fun a b => Orders.order n a b i.val)
      ((actual_mark_step K).on_cell g m hm t ht) ((actual_trace_step K).on_cell g m hm t ht)
  · intro g t hp ht
    change Orders.order n (mark K g t) (common K g t) i.val = 0
    rw [(actual_mark_step K).off_grid g t hp ht, (actual_trace_step K).off_grid g t hp ht]
    simp [Orders.order, Orders.offset]

theorem orders_bound (n : ℕ) (i : Fin (n+1)) (u : ℝ) (hu : 0 < u) :
    Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i.val ≤ 3*n := by
  have ha : orderAt (1/u) ≤ 2 := by unfold orderAt; split_ifs <;> decide
  have ht := Trace.cut_bounds 192 u
  have h := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192) hu
  have he : orderAt (1/u) ≤ 2 * (Trace.cut 192 u).toNat := by omega
  generalize orderAt (1/u) = a at ha he ⊢
  have hb : (Trace.cut 192 u).toNat ≤ 2 := by omega
  generalize (Trace.cut 192 u).toNat = b at hb he ⊢
  unfold Orders.order Orders.offset
  interval_cases a <;> interval_cases b <;> omega

#print axioms actualZ_tail
#print axioms actualZ_mono
#print axioms actual_trace_cell
#print axioms actual_mark_cell
#print axioms actual_trace_step
#print axioms actual_mark_step
#print axioms orders_step
#print axioms orders_bound
end
end Global366.SlotEnergy
