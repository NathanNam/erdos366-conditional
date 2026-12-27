import ChangeBase
/-! Nonzero witnesses, exact principal images and true base minima. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

namespace Rows
variable (B : Rows F ι m)
def Independent : Prop :=
  ∀ i, ∃ u, F.atShift (B.slot i) (dot (B.row i) u) ≠ 0 ∧
    ∀ j, j ≠ i → B.slot j = B.slot i → dot (B.row j) u = 0

def values (k : ι → ℕ) (i : ι) : Set ℝ :=
  {x | ∃ u ∈ B.ker k, B.read i (k i) u ≠ 0 ∧ ord p (B.read i (k i) u) = x}

theorem ker_zero : B.ker 0 = ⊤ := by
  ext u
  exact iff_of_true (fun i => by simp) (Submodule.mem_top)

variable [Fintype ι]

theorem witness (h : B.Independent) (k : ι → ℕ) (i : ι) :
    ∃ u ∈ B.ker k, B.read i (k i) u ≠ 0 := by
  classical
  obtain ⟨z,hz,hz'⟩ := h i
  let t := univ.filter fun j => B.slot i ≠ B.slot j
  let b := ∏ j ∈ t, (B.pt j).ξ ^ k j
  have hb : F.atShift (B.slot i) b ≠ 0 := by
    unfold b
    rw [map_prod]
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    rw [map_pow]
    exact pow_ne_zero _ (F.atShift_ξ_ne (mem_filter.mp hj).2)
  let u := ((B.pt i).ξ^(k i)*b) • z
  have he (l : ι) : dot (B.row l) u = (B.pt i).ξ^(k i)*(b*dot (B.row l) z) := by
    unfold u
    rw [dot_mul,mul_assoc]
  refine ⟨u,?_,?_⟩
  · intro l
    rw [he]
    by_cases hl : l = i
    · subst l
      exact dvd_mul_right _ _
    by_cases hs : B.slot l = B.slot i
    · rw [hz' l hl hs,mul_zero,mul_zero]
      exact dvd_zero _
    have hd : (B.pt l).ξ^k l ∣ b :=
      dvd_prod_of_mem (fun j => (B.pt j).ξ^k j) (mem_filter.mpr ⟨mem_univ l,Ne.symm hs⟩)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  · rw [B.read_at (he i),map_mul]
    exact div_ne_zero (mul_ne_zero hb hz) (B.hn i)

theorem image (h : B.Independent) {k : ι → ℕ} (hk : (B.ker k).FG) (i : ι) :
    ∃ z : ℂ_[p], z ≠ 0 ∧
      IsLeast (B.values k i) (ord p z) ∧
      (∀ u ∈ B.ker k, ∃ y : ℂ_[p], ‖y‖ ≤ 1 ∧ B.read i (k i) u = z*y) ∧
      (∀ y : ℂ_[p], ‖y‖ ≤ 1 → ∃ u ∈ B.ker k, B.read i (k i) u = z*y) := by
  obtain ⟨u,hu,best⟩ := maxReading F hk (B.linear k i)
  obtain ⟨v,hv,hn⟩ := B.witness h k i
  have hz := norm_pos_iff.mp ((norm_pos_iff.mpr hn).trans_le (best v hv))
  refine ⟨_,hz,⟨⟨u,hu,hz,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨w,hw,hne,rfl⟩
    exact (VExact.of_log (p:=p.val) hne).bound_iff.mp
      ((VExact.of_log (p:=p.val) hz).bound.of_norm_le (best w hw))
  · intro w hw
    refine ⟨B.read i (k i) w / B.read i (k i) u,?_,(mul_div_cancel₀ _ hz).symm⟩
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hz)).mpr (best w hw)
  · intro y hy
    refine ⟨F.br (B.slot i) y • u,(B.ker k).smul_mem _ hu,?_⟩
    rw [(B.linear k i).2 _ _ hu,F.br_spec _ hy,mul_comm]
end Rows

end
end Global366.Change

#print axioms Global366.Change.Rows.image
