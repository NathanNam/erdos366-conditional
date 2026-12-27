import GainArch

/-! Equality of positive-level dimensions determines every sum of a
function of the row orders that vanishes at zero, including squares.
No bound on the orders is needed as input. -/
namespace Global366.GainLink
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {I J : Type} [Fintype I] [Fintype J]

theorem levels_telescope (q : I → ℕ) (f : ℕ → ℝ) (hf : f 0 = 0)
    (N : ℕ) (hN : ∀ i, q i ≤ N) :
    (∑ i, f (q i)) = ∑ k ∈ range N, (f (k+1)-f k) *
      (∑ i, if k+1 ≤ q i then (1:ℝ) else 0) := by
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s:=range N)]
  apply sum_congr rfl
  intro i _
  have he : (range N).filter (fun k => k+1 ≤ q i) = range (q i) := by
    ext k
    simp only [mem_filter,mem_range]
    have := hN i
    omega
  rw [← sum_filter,he,sum_range_sub,hf,sub_zero]

theorem levels_moment (q : I → ℕ) (r : J → ℕ)
    (h : ∀ b : ℕ, 0 < b → (∑ i, if b ≤ q i then (1:ℝ) else 0) =
      ∑ j, if b ≤ r j then (1:ℝ) else 0) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ i, f (q i)) = ∑ j, f (r j) := by
  let N := max (univ.sup q) (univ.sup r)
  have hq (i : I) : q i ≤ N := (le_sup (f:=q) (mem_univ i)).trans (le_max_left _ _)
  have hr (j : J) : r j ≤ N := (le_sup (f:=r) (mem_univ j)).trans (le_max_right _ _)
  rw [levels_telescope q f hf N hq,levels_telescope r f hf N hr]
  exact sum_congr rfl (fun k _ => by rw [h (k+1) (Nat.succ_pos _)])

theorem levels_square (q : I → ℕ) (r : J → ℕ)
    (h : ∀ b : ℕ, 0 < b → (∑ i, if b ≤ q i then (1:ℝ) else 0) =
      ∑ j, if b ≤ r j then (1:ℝ) else 0) :
    (∑ i, (q i : ℝ)^2) = ∑ j, (r j : ℝ)^2 :=
  levels_moment q r h (fun k => (k:ℝ)^2) (by simp)

theorem level_count (q : I → ℕ) (b : ℕ) :
    (∑ i, if b ≤ q i then (1:ℝ) else 0) = Fintype.card {i // b ≤ q i} := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fintype.card_subtype]

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem level_count_of_span (q : I → ℕ) (r : J → ℕ) (b : ℕ)
    (u : {i // b ≤ q i} → V) (v : {j // b ≤ r j} → V)
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (he : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∑ i, if b ≤ q i then (1:ℝ) else 0) = ∑ j, if b ≤ r j then (1:ℝ) else 0 := by
  rw [level_count,level_count,← finrank_span_eq_card hu,← finrank_span_eq_card hv,he]

theorem levels_square_of_span (q : I → ℕ) (r : J → ℕ)
    (u : I → V) (v : J → V)
    (hu : LinearIndependent K u) (hv : LinearIndependent K v)
    (he : ∀ b : ℕ, 0 < b →
      Submodule.span K (Set.range (fun i : {i // b ≤ q i} => u i.val)) =
      Submodule.span K (Set.range (fun j : {j // b ≤ r j} => v j.val))) :
    (∑ i, (q i : ℝ)^2) = ∑ j, (r j : ℝ)^2 := by
  apply levels_square q r
  intro b hb
  exact level_count_of_span q r b (fun i => u i.val) (fun j => v j.val)
    (hu.comp _ Subtype.val_injective) (hv.comp _ Subtype.val_injective) (he b hb)

end
end Global366.GainLink
#print axioms Global366.GainLink.levels_telescope
#print axioms Global366.GainLink.levels_moment
#print axioms Global366.GainLink.levels_square
#print axioms Global366.GainLink.level_count
#print axioms Global366.GainLink.level_count_of_span
#print axioms Global366.GainLink.levels_square_of_span
