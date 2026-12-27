import PivotState

/-! First phase: an arbitrary ordered list of slots. The two actual
costs are infima of rank-two and degree-n outputs respectively. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {p : Nat.Primes} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
variable (P : ι → Point p A) (D : Data ι) (W : ι → A)

def weight (i : ι) : ℝ := ord p ((P i).θ (W i))
def Sound (T : ι → Quad A) (a : ι → ℝ) : Prop :=
  ∀ i, VExact p.val ((P i).θ (T i).det) (D.z a i + 2 * weight P W i)
def Contacts : Prop :=
  ∀ i j, i ≠ j → VExact p.val ((P i).θ (P j).ξ) (D.raw i j)

theorem z_inc (a : ι → ℝ) (i j : ι) :
    D.z (inc a i) j = D.z a j + D.raw j i := by
  simp [Data.z,inc,mul_add,mul_ite,sum_add_distrib]

theorem sound_update (hc : Contacts P D) (T : ι → Quad A) (a : ι → ℝ)
    (h : Sound P D W T a) (i : ι) : Sound P D W (update P T i) (inc a i) := by
  intro j
  rw [update_det P T i j (h i).ne,z_inc]
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,mul_one,D.diag,add_zero]
    exact h i
  · rw [ite_eq_right hj,map_mul,add_right_comm]
    exact (h j).mul (hc j i hj)

def endState : (ι → Quad A) → List ι → (ι → Quad A)
  | T,[] => T
  | T,i::L => endState (update P T i) L

def readRank : (ι → Quad A) → List ι → List (ι × ℝ)
  | _,[] => []
  | T,i::L => (i,rankMin (P i) (T i).a (T i).b (W i)) :: readRank (update P T i) L

def readBlocks (n : ℕ) : (ι → Quad A) → (ι → ℕ) → List ι → ℝ
  | _,_,[] => 0
  | T,k,i::L => D.discount i *
      block (P i) n (k i) (T i).a (T i).b (T i).c (T i).d (W i) +
      readBlocks n (update P T i) (fun j => k j + if j=i then 1 else 0) L

omit [Fintype ι] in
theorem read_slots (T : ι → Quad A) (L : List ι) : (readRank P W T L).map Prod.fst = L := by
  induction L generalizing T with
  | nil => rfl
  | cons i L ih => rw [readRank,List.map_cons,ih]

theorem walk (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (n : ℕ) (T : ι → Quad A) (a : ι → ℝ) (k : ι → ℕ) (L : List ι)
    (h : Sound P D W T a) :
    Sound P D W (endState P T L) (finish a L) ∧
    readBlocks P D W n T k L = D.rank n a (readRank P W T L) := by
  induction L generalizing a T k with
  | nil => exact ⟨h,rfl⟩
  | cons i L ih =>
    obtain ⟨hh,he⟩ := ih (update P T i) (inc a i) (fun j => k j + if j=i then 1 else 0)
      (sound_update P D W hc T a h i)
    refine ⟨hh,?_⟩
    have hi : VExact p.val ((P i).θ (W i)) (weight P W i) := VExact.of_log (hw i)
    have hdet : VExact p.val ((P i).θ ((T i).a*(T i).d-(T i).b*(T i).c))
        (D.z a i+2*weight P W i) := h i
    rw [readBlocks,he,readRank,Data.rank,block_layer n (k i) hi hdet]

omit [DecidableEq ι] in
theorem initial (T : ι → Quad A) (h : ∀ i,
    VExact p.val ((P i).θ (T i).det) (2*weight P W i)) : Sound P D W T 0 := by
  intro i
  simpa [Data.z] using h i

end
end Global366.SymStep
#print axioms Global366.SymStep.sound_update
#print axioms Global366.SymStep.read_slots
#print axioms Global366.SymStep.walk
#print axioms Global366.SymStep.initial
