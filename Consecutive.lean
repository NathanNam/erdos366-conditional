import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import QuarticResult
import CubeBound
import CubeSharp
import PairResult
import OcticRoots
import OcticLocal

namespace Consecutive366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic PowerfulPair
set_option autoImplicit false
set_option exponentiation.threshold 12000

theorem comparison : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

theorem four_three (scan : FourPair.EmptyScan)
    {U T : ℕ} (hu : 0 < U) (ht : 0 < T) (near : U = T+1 ∨ T = U+1)
    (hf : Nat.Full 4 U) (hg : Nat.Full 3 T) : False :=
  FourPair.exclude comparison scan hu ht near hf hg

theorem remaining (scan : FourPair.EmptyScan)
    {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (∃ p ∈ n.primeFactors, n.factorization p = 2) ∨
    (Nat.Full 3 n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 3) ∧
      (∃ p ∈ (n+1).primeFactors, (n+1).factorization p = 3)) :=
  FourPair.remaining comparison scan hn hf hg

theorem three_three {U T : ℕ} (hu : 0 < U) (ht : 0 < T) (near : U = T+1 ∨ T = U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) :
    U < 2^172 ∧ T < 2^172 ∧
    ∃ a : CubePair.Rep U, ∃ b : CubePair.Rep T,
      CubePair.Thin a.y a.r ∧ CubePair.Thin b.y b.r ∧
      a.weight * b.weight < 2^11532 ∧ min a.weight b.weight < 2^5766 := by
  have hi := CubePair.sharp comparison hu ht near hf hg
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hi, lt_of_le_of_lt (le_max_right _ _) hi,
    (CubePair.conclusion comparison hu ht near hf hg).2.2⟩

theorem powerful_three {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (n+1)^16 * (H n)^4 * (H (n+1))^3 < 2^2768 * (A n)^145 ∧
    (n+1)^16 * (H (n+1))^4 * (H n)^3 < 2^2768 * (A n)^135 :=
  PowerfulPair.original comparison hn hf hg

theorem by_square_part {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    n+1 < 2^173 * (A n)^9 :=
  PowerfulPair.simple comparison hn hf hg

open OcticGlobal in
theorem uniform {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a=b+1 ∨ b=a+1)
    (hc : Nat.Full 3 a) (hp : Nat.Full 2 b) : max a b < 2^456 := by
  have ex : ∃ B : ℤ, B.natAbs = b ∧ (B-1).natAbs = a := by
    rcases near with h|h
    · exact ⟨-(b:ℤ),by omega,by omega⟩
    · exact ⟨b,by omega,by omega⟩
  obtain ⟨B,hb',ha'⟩ := ex
  apply OcticScore.finish ha hb near
  intro hb0
  obtain ⟨X,hx⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (show 0 < 2 by decide)
  obtain ⟨w,h⟩ := factored_exists X
  obtain ⟨v,h'⟩ := factored_exists (-X)
  have scores := OcticScore.allScores h h' hx (by omega) (by omega) (hb'.symm ▸ hp) (ha'.symm ▸ hc)
  have res := bound comparison h h' hx (by omega) (by norm_num : (1:ℝ)<3.87)
    (OcticScore.price _) scores
  rwa [hb',ha'] at res

theorem original_bound {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    n+1 < 2^456 := by
  exact lt_of_le_of_lt (le_max_left _ _) (uniform (Nat.succ_pos n) hn (.inl rfl) hg hf)

theorem bounded_iff :
    (∃ n : ℕ, 0 < n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)) ↔
    (∃ n : ℕ, 0 < n ∧ n+1 < 2^456 ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1)) := by
  constructor
  · rintro ⟨n,hn,hf,hg⟩
    exact ⟨n,hn,original_bound hn hf hg,hf,hg⟩
  · rintro ⟨n,hn,_,hf,hg⟩
    exact ⟨n,hn,hf,hg⟩

end Consecutive366

#print Nat.Full
#check Consecutive366.original_bound
#check Consecutive366.bounded_iff
#check Consecutive366.by_square_part
#check Consecutive366.four_three
#check Consecutive366.remaining
#check Consecutive366.three_three
#check Consecutive366.powerful_three
#print axioms Consecutive366.comparison
#print axioms Consecutive366.four_three
#print axioms Consecutive366.remaining
#print axioms Consecutive366.three_three
#print axioms Consecutive366.powerful_three
#print axioms Consecutive366.by_square_part
#print axioms Consecutive366.uniform
#print axioms Consecutive366.original_bound
#print axioms Consecutive366.bounded_iff
