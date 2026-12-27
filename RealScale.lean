import ChangeCombined

/-! Divide each output by its own nonzero scalar while keeping the original
integral columns and prefix kernels. The correction is the discounted
valuation of this denominator times the number of occurrences of the row. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {F : Fontaine p} {ι : Type}

def scaledValues {m : ℕ} (B : Rows F ι m) (z : ι → ℂ_[p]) (k : ι → ℕ) (i : ι) : Set ℝ :=
  {x | ∃ u ∈ B.ker k, B.read i (k i) u / z i ≠ 0 ∧
    ord p (B.read i (k i) u / z i) = x}

def scaledCost [DecidableEq ι] {m : ℕ} (B : Rows F ι m) (z : ι → ℂ_[p]) :
    (ι → ℕ) → List ι → ℝ
  | _, [] => 0
  | k, i::L => B.discount i * sInf (scaledValues B z k i) +
      scaledCost B z (Rows.inc k i) L

variable [DecidableEq ι] [Fintype ι] {m : ℕ}

omit [DecidableEq ι] in
theorem scaled_least (B : Rows F ι m) (hb : B.Independent)
    (z : ι → ℂ_[p]) (hz : ∀ i, z i ≠ 0)
    (k : ι → ℕ) (hk : (B.ker k).FG) (i : ι) :
    IsLeast (scaledValues B z k i) (sInf (B.values k i) - ord p (z i)) := by
  obtain ⟨v, _, hv, _, _⟩ := B.image hb hk i
  rw [hv.csInf_eq]
  have hd : VExact p.val (z i) (ord p (z i)) := VExact.of_log (hz i)
  constructor
  · obtain ⟨u, hu, hn, he⟩ := hv.1
    exact ⟨u, hu, div_ne_zero hn (hz i), by rw [SymStep.ord_div hn hd, he]⟩
  · rintro _ ⟨u, hu, hn, rfl⟩
    have hne : B.read i (k i) u ≠ 0 := by
      intro h
      exact hn (by rw [h, zero_div])
    rw [SymStep.ord_div hne hd]
    exact sub_le_sub (hv.2 ⟨u, hu, hne, rfl⟩) le_rfl

theorem scaled_cons (B : Rows F ι m) (z : ι → ℂ_[p]) (i : ι) (L : List ι) :
    (∑ j, B.discount j * ((i::L).count j:ℝ) * ord p (z j)) =
      (∑ j, B.discount j * (L.count j:ℝ) * ord p (z j)) + B.discount i * ord p (z i) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · rw [List.count_cons_self, Nat.cast_add, Nat.cast_one]
    ring
  · intro j _ hj
    rw [List.count_cons_of_ne (Ne.symm hj), sub_self]

theorem scaled_walk (B : Rows F ι m) (hb : B.Independent)
    (z : ι → ℂ_[p]) (hz : ∀ i, z i ≠ 0)
    (k : ι → ℕ) (hk : (B.ker k).FG) (L : List ι) :
    B.cost k L = scaledCost B z k L + ∑ i, B.discount i * (L.count i:ℝ) * ord p (z i) := by
  induction L generalizing k with
  | nil => simp [Rows.cost, scaledCost]
  | cons i L ih =>
    rw [Rows.cost, scaledCost, (scaled_least B hb z hz k hk i).csInf_eq,
        ih _ (B.fg_next hk i), scaled_cons]
    ring

theorem scaled_eq (B : Rows F ι m) (hb : B.Independent)
    (z : ι → ℂ_[p]) (hz : ∀ i, z i ≠ 0) (L : List ι) :
    B.cost 0 L = scaledCost B z 0 L + ∑ i, B.discount i * (L.count i:ℝ) * ord p (z i) :=
  scaled_walk B hb z hz 0 (by rw [B.ker_zero]; exact Module.Finite.fg_top) L

#print axioms scaled_least
#print axioms scaled_cons
#print axioms scaled_walk
#print axioms scaled_eq
end
end Global366.RealLocal
