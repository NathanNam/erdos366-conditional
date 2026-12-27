import ChangeCombined

/-! One ordered list of row visits works for an entire parameter family.
Its total cost is a function on the parameter space. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m : ℕ} {ι α : Type} {F : Fontaine p}
variable [DecidableEq ι] {B : α → Rows F ι m} {k l v : ι → ℕ} {x y : α → ℝ}

def Path (B : α → Rows F ι m) (k l : ι → ℕ) (x : α → ℝ) : Prop :=
  ∃ L : List ι, (∀ i, k i + L.count i = l i) ∧
    ∀ a (M : List ι), (B a).cost k (L++M) = x a + (B a).cost l M

theorem Path.empty (B : α → Rows F ι m) (k : ι → ℕ) : Path B k k 0 :=
  ⟨[],by simp,by simp⟩

theorem Path.trans (h : Path B k l x) (h' : Path B l v y) :
    Path B k v (x+y) := by
  obtain ⟨L,hL,hc⟩ := h
  obtain ⟨N,hN,hd⟩ := h'
  refine ⟨L++N,fun i => ?_,fun a M => ?_⟩
  · rw [List.count_append,← add_assoc,hL,hN]
  · rw [List.append_assoc,hc,hd,Pi.add_apply,add_assoc]

theorem Path.one (B : α → Rows F ι m) (k : ι → ℕ) (i : ι) :
    Path B k (Rows.inc k i) (fun a => (B a).discount i * sInf ((B a).values k i)) := by
  refine ⟨[i],fun j => ?_,fun a M => ?_⟩
  · by_cases hj : j=i <;> simp [Rows.inc,hj,Ne.symm]
  · simp [Rows.cost]

theorem Path.realize (h : Path B 0 l x) :
    ∃ L : List ι, (∀ i, L.count i = l i) ∧ ∀ a, (B a).cost 0 L = x a := by
  obtain ⟨L,hL,hc⟩ := h
  exact ⟨L,fun i => by simpa using hL i,fun a => by simpa [Rows.cost] using hc a []⟩

end
end Global366.RealLocal

#print axioms Global366.RealLocal.Path.empty
#print axioms Global366.RealLocal.Path.trans
#print axioms Global366.RealLocal.Path.one
#print axioms Global366.RealLocal.Path.realize
