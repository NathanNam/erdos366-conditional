import ChangeConstants
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

variable {n : ℕ}
def firstCount (a : Fin 8 → ℕ) (i : Fin 8) (b l : ℕ) (r : Fin 8 × Fin (n+1)) :=
  r.2.val * a r.1 + if r.1 = i then min b r.2.val + (if l < r.2.val then 1 else 0) else 0

def tailCount (a k : Fin 8 → ℕ) (i : Fin 8) (l : ℕ) (r : Fin 8 × Fin (n+1)) :=
  r.2.val * a r.1 + k r.1 + if r.1 = i ∧ r.2.val < l then 1 else 0

end
end Global366.Change
