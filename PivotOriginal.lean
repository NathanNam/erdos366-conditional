import PivotPrefix
/-! In the first phase, take infima on the original simultaneous lattice.
The definition of originalBlocks never invokes a change of basis. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets PivotMean Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {A ι : Type} [CommRing A]
variable (P : ι → Point p A) (D : Data ι) (W : ι → A)
variable (n : ℕ) (S : ι → Quad A)

def originalValues (k : ι → ℕ) (i : ι) (b l : ℕ) : Set ℝ :=
  {x | ∃ u : ℕ → A, prefixKernel P n S k u ∧
    rawBefore (P i) n (k i) (mat n (S i)) b l u ∧ ∃ v : A,
    applyRow n (mat n (S i)) l u = (P i).ξ^(l*k i+b)*v ∧
    (P i).θ v ≠ 0 ∧ ord p ((P i).θ v / (P i).θ (W i) ^ n) = x}

variable {P n S} {T : ι → Quad A} {k : ι → ℕ}

theorem Chart.original_eq (C : Chart P n S T k) (i : ι) (b l : ℕ) (hl : l ≤ n) :
    originalValues P W n S k i b l =
      rawValues (P i) n (k i) (residual (P i) n (k i) (T i).a (T i).b (T i).c (T i).d)
        (W i) b l := by
  have h (u : ℕ → A) :
      rawBefore (P i) n (k i) (mat n (S i)) b l (C.map u) ↔
      rawBefore (P i) n (k i) (residual (P i) n (k i) (T i).a (T i).b (T i).c (T i).d) b l u := by
    apply and_congr
    · exact forall_congr' fun r => forall_congr' fun hr => by rw [C.rows i r hr]
    · exact forall_congr' fun r => forall_congr' fun _ =>
        forall_congr' fun hr => by rw [C.rows i r hr]
  ext x
  constructor
  · rintro ⟨v,hv,ha,z,hz,hh⟩
    obtain ⟨u,rfl⟩ := C.onto v hv
    exact ⟨u,(h u).mp ha,z,(C.rows i l hl u).symm.trans hz,hh⟩
  · rintro ⟨u,ha,z,hz,hh⟩
    exact ⟨C.map u,C.valid u,(h u).mpr ha,z,(C.rows i l hl u).trans hz,hh⟩

variable [DecidableEq ι]
def originalBlocks (P : ι → Point p A) (D : Data ι) (W : ι → A) (n : ℕ)
    (S : ι → Quad A) : (ι → ℕ) → List ι → ℝ
  | _,[] => 0
  | k,i::L => D.discount i * (∑ b ∈ range n, ∑ l ∈ range (n+1),
      if b < l then sInf (originalValues P W n S k i b l) else 0) +
      originalBlocks P D W n S (Chart.bump k i) L

variable [Fintype ι]
theorem Chart.blocks (hc : Contacts P D) (C : Chart P n S T k)
    {a : ι → ℝ} (h : Sound P D W T a) (L : List ι) :
    originalBlocks P D W n S k L = readBlocks P D W n T k L := by
  induction L generalizing T k a with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨C'⟩ := C.step i (h i).ne
    rw [originalBlocks,readBlocks,ih C' (sound_update P D W hc T _ h i)]
    apply congrArg (fun x => D.discount i * x + readBlocks P D W n (update P T i) (Chart.bump k i) L)
    unfold block
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro l hl
    rw [C.original_eq W i b l (Nat.lt_succ_iff.mp (mem_range.mp hl))]

theorem degree_one (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    {a : ι → ℝ} (h : Sound P D W T a) (k : ι → ℕ) (L : List ι) :
    readBlocks P D W 1 T k L = twoCost P D W T L := by
  unfold twoCost
  induction L generalizing T k a with
  | nil => rfl
  | cons i L ih =>
    rw [readBlocks,readRank,Data.pivots,ih (sound_update P D W hc T _ h i)]
    have hw' : VExact p.val ((P i).θ (W i)) (weight P W i) := VExact.of_log (hw i)
    have hd : VExact p.val ((P i).θ ((T i).a*(T i).d-(T i).b*(T i).c))
        (D.z a i+2*weight P W i) := h i
    rw [pivot_step 1 _ hw' hd,Orders.J]
    push_cast
    ring

theorem original_schedule (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (n : ℕ) (he : Even n) (S : ι → Quad A)
    (h : ∀ i, VExact p.val ((P i).θ (S i).det) (2*weight P W i))
    (a t : ι → ℕ) (ht : ∀ i, a i ≤ 2*t i)
    (L M : List ι) (hL : ∀ i, L.count i = a i)
    (hM : ∀ i, M.count i = Orders.offset n (a i) (t i)) :
    originalBlocks P D W n S 0 L + suffix P D n W (powers n (endState P S L)) M =
      Orders.J n * (originalBlocks P D W 1 S 0 L - D.C (fun i => (a i:ℝ))/2) +
        (n+1:ℝ) * D.C (fun i => (n:ℝ)*t i) := by
  have hi := initial P D W S h
  rw [Chart.blocks D W hc (Chart.start P n S) hi,Chart.blocks D W hc (Chart.start P 1 S) hi,
    degree_one D W hw hc hi]
  exact schedule P D W hw hc n he S h a t ht L M hL hM

end
end Global366.SymStep
#print axioms Global366.SymStep.Chart.original_eq
#print axioms Global366.SymStep.Chart.blocks
#print axioms Global366.SymStep.degree_one
#print axioms Global366.SymStep.original_schedule
