import BriefIndex

/-! Summation by parts on the complete list of jumps, including 192. -/
namespace Global366.Fixed
open Finset PrimeTrace
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem by_parts (f g w : ℕ → ℝ) (hg : g 0 = 0)
    (hw : ∀ i, w i = g (d (pos i)) - g (d (pos i - 1))) :
    (∑ i ∈ range 96, w i * f (pos i)) =
      ∑ m ∈ range 191, g (d (m+1)) * (f (m+1) - f (m+2)) := by
  let idx (i : ℕ) := pos i - 1
  let term (m : ℕ) := (g (d (m+1)) - g (d m)) * f (m+1)
  have hinj : Set.InjOn idx (↑(range 96) : Set ℕ) := by
    intro i hi k hk hik
    have h1 := pos_bounds i (mem_range.mp hi)
    have h2 := pos_bounds k (mem_range.mp hk)
    apply pos_strictMono.injective
    unfold idx at hik
    omega
  have hsub : (range 96).image idx ⊆ range 192 := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have h := pos_bounds i (mem_range.mp hi)
    rw [mem_range]
    unfold idx
    omega
  calc
    _ = ∑ m ∈ (range 96).image idx, term m := by
      rw [sum_image hinj]
      refine sum_congr rfl ?_
      intro i hi
      have h := pos_bounds i (mem_range.mp hi)
      unfold term idx
      rw [show pos i - 1 + 1 = pos i by omega,hw]
    _ = ∑ m ∈ range 192, term m := by
      refine sum_subset hsub ?_
      intro m hm hmiss
      have hd : d (m+1) = d m := by
        by_contra h
        obtain ⟨i,hi,he⟩ := pos_complete (m+1) (by omega)
          (mem_range.mp hm) (by simpa using h)
        exact hmiss (mem_image.mpr ⟨i,mem_range.mpr hi,by simp [idx,he]⟩)
      simp [term,hd]
    _ = _ := by
      change (∑ m ∈ range (191+1), (g (d (m+1)) - g (d m)) * f (m+1)) = _
      simp only [sub_mul,mul_sub,sum_sub_distrib]
      rw [sum_range_succ _ 191,sum_range_succ' _ 191]
      simp only [show d (191+1) = 0 by decide,show d 0 = 0 by decide,hg,zero_mul,add_zero]

theorem telescope (f : ℕ → ℝ) :
    (∑ i ∈ range 96, jump i * f (pos i)) =
      ∑ m ∈ range 191, (d (m+1) : ℝ) * (f (m+1) - f (m+2)) :=
  by_parts f (fun n => (n : ℝ)) jump (by simp) jump_eq

theorem telescope_sq (f : ℕ → ℝ) :
    (∑ i ∈ range 96, sqJump i * f (pos i)) =
      ∑ m ∈ range 191, (d (m+1) : ℝ)^2 * (f (m+1) - f (m+2)) :=
  by_parts f (fun n => (n : ℝ)^2) sqJump (by simp) sqJump_eq

end Global366.Fixed

#print axioms Global366.Fixed.telescope
#print axioms Global366.Fixed.telescope_sq
