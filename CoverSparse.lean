import CoverSparseArch

/-! A direct proof for sparse profitable flags, independent of stability.
Flags making no gain above scalar overlap need no charge. -/
namespace Global366
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {E : Type} [Field E] [NumberField E]
variable {x y : E} {S : Finset Nat.Primes} {T : Family E} {L : Finset Flag}

theorem covers_short (ht : admissible S x y T) (hc : Covers S T L) :
    Covers S T (L.filter fun f => flagHeight f < Bsource/2) := by
  intro p hp v h
  obtain ⟨f,hf,he⟩ := hc p hp v h
  refine ⟨f,mem_filter.mpr ⟨hf,?_⟩,he⟩
  rw [same_height he]
  exact lt_of_not_ge (fun hu => h.not_ge (zero_ceiling (ht p hp v) (Or.inr hu)))

theorem narrow_one {f : Flag} (he : f.form=1) : flagHeight f ≤ 0.072 := by
  rw [flagHeight,f.height,he]
  norm_num only [Int.cast_one,one_pow,mul_one]
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,
    Real.log_pow,Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9,Spectral93.log_three.1]

theorem contact_other (hn : Nonrational x y) (S : Finset Nat.Primes) (f : Flag)
    (hs : flagHeight f < Bsource/2) (he : f.form ≠ 1) :
    rate f * contactSum S f x y ≤ 0.19961 * (projective x y + 1.05) := by
  have hr : rate f ≤ 0.19961 := by unfold rate; rw [ite_eq_right he]; split <;> norm_num
  exact mul_le_mul hr (by linarith only [contact_le hn S f,short_height f hs])
    (sum_nonneg (fun p _ => detAt_nonneg hn f p)) (by norm_num)

theorem contact_small (hn : Nonrational x y) (S : Finset Nat.Primes) (f : Flag)
    (hs : flagHeight f < Bsource/2) (hh : 1 ≤ projective x y) :
    rate f * contactSum S f x y ≤ 0.41021 * (projective x y + 0.072) := by
  by_cases he : f.form = 1
  · rw [rate,ite_eq_left he]
    linarith only [contact_le hn S f,narrow_one he]
  · linarith only [contact_other hn S f hs he,hh]

theorem contact_small_sum (hn : Nonrational x y) (S : Finset Nat.Primes)
    (hs : ∀ f ∈ L, flagHeight f < Bsource/2) (hh : 1 ≤ projective x y)
    {n : ℕ} (hc : L.card ≤ n) :
    ∑ f ∈ L, rate f * contactSum S f x y ≤ n * (0.41021 * (projective x y + 0.072)) := by
  have h := sum_le_sum (s:=L) (fun f hf => contact_small hn S f (hs f hf) hh)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith only [hh]))

theorem sparse_one (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 1) (hh : 1.504 ≤ height S x y) :
    gain S T ≤ Target x y S := by
  obtain ⟨L,hc,hl⟩ := hs
  apply contact_paid hn ht (covers_short ht hc)
  rw [← height_eq S ho,mass]
  rw [← height_eq S ho] at hh
  have h := contact_small_sum hn S (L:=L.filter fun f => flagHeight f < Bsource/2)
    (fun _ hf => (mem_filter.mp hf).2) (by linarith only [hh]) ((card_filter_le ..).trans hl)
  rw [Nat.cast_one] at h
  linarith only [h,charge_upper,hh]

theorem sparse_two_sharp (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 2) (hh : 2.764 ≤ height S x y) :
    gain S T ≤ Target x y S := by
  obtain ⟨L,hc,hl⟩ := hs
  apply contact_paid hn ht (covers_short ht hc)
  rw [← height_eq S ho,mass]
  rw [← height_eq S ho] at hh
  have h := contact_small_sum hn S (L:=L.filter fun f => flagHeight f < Bsource/2)
    (fun _ hf => (mem_filter.mp hf).2) (by linarith only [hh]) ((card_filter_le ..).trans hl)
  rw [Nat.cast_ofNat] at h
  linarith only [h,charge_upper,hh]

theorem sparse_two (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 2) (hh : 3 ≤ height S x y) :
    gain S T ≤ Target x y S :=
  sparse_two_sharp hn ho ht hs (by linarith only [hh])

theorem sparse_three_mixed (hn : Nonrational x y) (ho : Off S x y)
    (ht : admissible S x y T) (hc : Covers S T L)
    (hs : ∀ f ∈ L, flagHeight f < Bsource/2)
    (hl : L.card ≤ 3) (he : ∃ f ∈ L, f.form ≠ 1) (hh : 5.194 ≤ height S x y) :
    gain S T ≤ Target x y S := by
  obtain ⟨f,hf,hne⟩ := he
  apply contact_paid hn ht hc
  rw [← height_eq S ho,mass,← add_sum_erase _ _ hf]
  rw [← height_eq S ho] at hh
  have hcard : (L.erase f).card ≤ 2 := by rw [card_erase_of_mem hf]; omega
  have h := contact_small_sum hn S (fun g hg => hs g (mem_of_mem_erase hg))
    (by linarith only [hh]) hcard
  rw [Nat.cast_ofNat] at h
  linarith only [h,contact_other hn S f (hs f hf) hne,charge_upper,hh]

theorem sparse_three_sharp (hn : Nonrational x y) (ho : Off S x y)
    (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 3) (hh : 9.937 ≤ height S x y) :
    gain S T ≤ Target x y S := by
  obtain ⟨L,hc,hl⟩ := hs
  let M := L.filter fun f => flagHeight f < Bsource/2
  have hM : Covers S T M := covers_short ht hc
  by_cases he : ∀ f ∈ M, f.form = 1
  · apply contact_paid hn ht (HexContacts.trio_covers hM he)
    rw [← height_eq S ho,mass]
    rw [← height_eq S ho] at hh
    linarith only [HexContacts.trio_rate hn S,charge_upper,Spectral93.log_three.1,hh]
  push Not at he
  exact sparse_three_mixed hn ho ht hM (fun _ hf => (mem_filter.mp hf).2)
    ((card_filter_le ..).trans hl) he (by linarith only [hh])

theorem sparse_three (hn : Nonrational x y) (ho : Off S x y)
    (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 3) (hh : 10 ≤ height S x y) :
    gain S T ≤ Target x y S :=
  sparse_three_sharp hn ho ht hs (by linarith only [hh])

end
end Global366
#check Global366.sparse_two
#check Global366.sparse_three
#print axioms Global366.sparse_one
#print axioms Global366.sparse_two_sharp
#print axioms Global366.sparse_three_mixed
#print axioms Global366.sparse_three_sharp
#print axioms Global366.sparse_two
#print axioms Global366.sparse_three
