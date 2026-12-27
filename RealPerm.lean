import ChangeCombined

/-! From adjacent exchanges to arbitrary reading orders.
Each prefix advances the finitely generated kernel. Swapping two adjacent
visits leaves the state for the suffix unchanged, including repeated rows. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Change
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes} {m : ℕ} {ι : Type} {F : Fontaine p} [DecidableEq ι]

theorem inc_comm (k : ι → ℕ) (i j : ι) :
    Rows.inc (Rows.inc k i) j = Rows.inc (Rows.inc k j) i := by
  funext l
  simp only [Rows.inc, add_right_comm]

theorem perm_cost (B : Rows F ι m)
    (hs : ∀ (k : ι → ℕ), (B.ker k).FG → ∀ i j : ι, B.cost k [i,j] = B.cost k [j,i])
    {L M : List ι} (h : L.Perm M) (k : ι → ℕ) (hk : (B.ker k).FG) :
    B.cost k L = B.cost k M := by
  induction h generalizing k with
  | nil => rfl
  | cons i _ ih =>
    rw [Rows.cost, Rows.cost, ih _ (B.fg_next hk i)]
  | swap i j L =>
    have he := hs k hk j i
    simp only [Rows.cost, add_zero, ← add_assoc] at he ⊢
    rw [he, inc_comm k j i]
  | trans _ _ ih₁ ih₂ => exact (ih₁ k hk).trans (ih₂ k hk)

theorem count_eq (B : Rows F ι m)
    (hs : ∀ (k : ι → ℕ), (B.ker k).FG → ∀ i j : ι, B.cost k [i,j] = B.cost k [j,i])
    (L M : List ι) (h : ∀ i, L.count i = M.count i) :
    B.cost 0 L = B.cost 0 M := by
  apply perm_cost B hs (List.perm_iff_count.mpr h)
  rw [B.ker_zero]
  exact Module.Finite.fg_top

#print axioms inc_comm
#print axioms perm_cost
#print axioms count_eq
end
end Global366.RealLocal
