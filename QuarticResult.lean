import QuarticEnd
import QuarticGood
import ThreePlace

namespace FourPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic QuarticGlobal
set_option autoImplicit false

theorem scores (z : ℤ) (w : Fin 4 → Qbar) (h : Factored z w)
    (h0 : z ≠ 0) (h1 : z-1 ≠ 0) (hu : Nat.Full 4 z.natAbs) (ht : Nat.Full 3 (z-1).natAbs) :
    Scores w (7/2) (localRate z.natAbs (z-1).natAbs) := by
  intro p σ
  by_cases hp : p.val = 3
  · exact at_three h h0 h1 hu ht σ hp
  · exact good h h0 h1 hu ht p hp σ

theorem exclude (g : Global Shape.Local) (scan : EmptyScan)
    {U T : ℕ} (hu : 0 < U) (ht : 0 < T) (near : U = T+1 ∨ T = U+1)
    (hf : Nat.Full 4 U) (hg : Nat.Full 3 T) : False :=
  reduce g scan scores hu ht near hf hg

theorem minimum_order {k n : ℕ} (h : Nat.Full k n) (h' : ¬Nat.Full (k+1) n) :
    ∃ p ∈ n.primeFactors, n.factorization p = k := by
  unfold Nat.Full at h'
  push Not at h'
  obtain ⟨p,hp,bad⟩ := h'
  have pp := Nat.prime_of_mem_primeFactors hp
  have nz := (Nat.mem_primeFactors.mp hp).2.2
  have hi := (pp.pow_dvd_iff_le_factorization nz).mp (h p hp)
  rw [pp.pow_dvd_iff_le_factorization nz] at bad
  exact ⟨p,hp,by omega⟩

theorem remaining (g : Global Shape.Local) (scan : EmptyScan)
    {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (∃ p ∈ n.primeFactors, n.factorization p = 2) ∨
    (Nat.Full 3 n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 3) ∧
      (∃ p ∈ (n+1).primeFactors, (n+1).factorization p = 3)) := by
  by_cases h : Nat.Full 3 n
  · exact Or.inr ⟨h,
      minimum_order h (fun bad => exclude g scan hn (by omega) (Or.inr rfl) bad hg),
      minimum_order hg (fun bad => exclude g scan (by omega) hn (Or.inl rfl) bad h)⟩
  · exact Or.inl (minimum_order hf h)
end FourPair

#check FourPair.exclude
#check FourPair.remaining
#print axioms FourPair.scores
#print axioms FourPair.exclude
#print axioms FourPair.remaining
