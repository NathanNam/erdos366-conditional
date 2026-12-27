import ChangeBridgeDefs
/-! A list of single row visits with a specified total. The extension
by any suffix keeps the ordered cost and records the ending counts. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

namespace Rows
variable [DecidableEq ι] {B : Rows F ι m} {k l v : ι → ℕ} {x y : ℝ}
def Path (B : Rows F ι m) (k l : ι → ℕ) (x : ℝ) : Prop :=
  ∃ L : List ι, (∀ i, k i + L.count i = l i) ∧
    ∀ M : List ι, B.cost k (L++M) = x + B.cost l M

theorem Path.empty (B : Rows F ι m) (k : ι → ℕ) : Path B k k 0 :=
  ⟨[],by simp,by simp⟩

theorem Path.trans (h : Path B k l x) (h' : Path B l v y) :
    Path B k v (x+y) := by
  obtain ⟨L,hL,hc⟩ := h
  obtain ⟨N,hN,hd⟩ := h'
  refine ⟨L++N,fun i => ?_,fun M => ?_⟩
  · rw [List.count_append,← add_assoc,hL,hN]
  · rw [List.append_assoc,hc,hd,add_assoc]

theorem Path.one (B : Rows F ι m) (k : ι → ℕ) (i : ι) :
    Path B k (inc k i) (B.discount i * sInf (B.values k i)) := by
  refine ⟨[i],fun j => ?_,fun M => ?_⟩
  · by_cases hj : j=i <;> simp [inc,hj,Ne.symm]
  · simp [cost]

theorem Path.realize (h : Path B 0 l x) :
    ∃ L : List ι, (∀ i, L.count i = l i) ∧ B.cost 0 L = x := by
  obtain ⟨L,hL,hc⟩ := h
  exact ⟨L,fun i => by simpa using hL i,by simpa [cost] using hc []⟩
end Rows

def target (n : ℕ) (a k : Fin 8 → ℕ) (r : Fin 8 × Fin (n+1)) := r.2.val*a r.1 + k r.1


end
end Global366.Change

#print axioms Global366.Change.Rows.Path.realize
