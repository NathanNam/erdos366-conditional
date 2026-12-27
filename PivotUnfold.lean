import PivotOriginal
import PivotTail

/-! Relate all full lists to the undivided original rows, including
the different powers already forced on every row by the first phase. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets PivotMean Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {A ι : Type} [CommRing A]
variable (P : ι → Point p A) (D : Data ι) (W : ι → A)
variable (n : ℕ) (S : ι → Quad A)

def fullKernel (a k : ι → ℕ) (u : ℕ → A) : Prop :=
  ∀ i, ∀ r ≤ n, (P i).ξ^(r*a i + k i) ∣ applyRow n (mat n (S i)) r u

def originalTailValues (a k : ι → ℕ) (i : ι) (r : Fin (n+1)) : Set ℝ :=
  {x | ∃ u : ℕ → A, fullKernel P n S a k u ∧ ∃ y : (Fin (n+1) → A),
    (∀ j : Fin (n+1), applyRow n (mat n (S i)) j.val u = (P i).ξ^(j.val*a i+k i) * y j) ∧
    (∀ l, l < r → ((P i).θ (W i)^n)⁻¹ * (P i).θ (y l) = 0) ∧
    ((P i).θ (W i)^n)⁻¹ * (P i).θ (y r) ≠ 0 ∧
    ord p (((P i).θ (W i)^n)⁻¹ * (P i).θ (y r)) = x}

variable {P n S} {T : ι → Quad A} {a : ι → ℕ}
namespace Chart

theorem finite_rows (C : Chart P n S T a) (u : ℕ → A) (i : ι) (r : Fin (n+1)) :
    applyRow n (mat n (S i)) r.val (C.map u) =
      (P i).ξ^(r.val*a i) * (powers n T i *ᵥ (fun l => u l.val)) r := by
  rw [C.eqn i r.val (Nat.lt_succ_iff.mp r.isLt)]
  apply congrArg ((P i).ξ^(r.val*a i) * ·)
  exact (Fin.sum_univ_eq_sum_range (fun j => mat n (T i) r.val j * u j) (n+1)).symm

theorem full_eq (C : Chart P n S T a) (k : ι → ℕ) (u : ℕ → A) :
    fullKernel P n S a k (C.map u) ↔ tailKernel P n (powers n T) k (fun l => u l.val) := by
  have eq (i : ι) (r : Fin (n+1)) :
      (P i).ξ^(r.val*a i+k i) ∣ applyRow n (mat n (S i)) r.val (C.map u) ↔
      (P i).ξ^(k i) ∣ (powers n T i *ᵥ fun l => u l.val) r := by
    rw [C.finite_rows,pow_add,((P i).reg.pow _).dvd_cancel_left]
  exact ⟨fun h i r => (eq i r).mp (h i _ (Nat.lt_succ_iff.mp r.isLt)),
    fun h i r hr => (eq i ⟨r,Nat.lt_succ_iff.mpr hr⟩).mpr (h i _)⟩

theorem tail_eq (C : Chart P n S T a) (k : ι → ℕ) (i : ι) (r : Fin (n+1)) :
    originalTailValues P W n S a k i r = tailValues P n W (powers n T) k i r := by
  have eq (u : ℕ → A) (j : Fin (n+1)) (y : A) :
      applyRow n (mat n (S i)) j.val (C.map u) = (P i).ξ^(j.val*a i+k i)*y ↔
      (powers n T i *ᵥ fun l => u l.val) j = (P i).ξ^(k i)*y := by
    rw [C.finite_rows,pow_add,mul_assoc]
    exact ⟨fun h => ((P i).reg.pow _) h,fun h => by rw [h]⟩
  ext x
  constructor
  · rintro ⟨u,h,y,hy,hrest⟩
    obtain ⟨v,rfl⟩ := C.onto u (fun j l hl =>
      (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (h j l hl))
    exact ⟨_,(C.full_eq k v).mp h,y,fun j => (eq v j _).mp (hy j),hrest⟩
  · rintro ⟨v,h,y,hy,hrest⟩
    let u : ℕ → A := fun l => if hl : l < n+1 then v ⟨l,hl⟩ else 0
    have he : (fun l : Fin (n+1) => u l.val) = v := by
      funext l
      simp only [u,dite_eq_left l.isLt]
    refine ⟨C.map u,(C.full_eq k u).mpr (by rw [he]; exact h),y,fun j => (eq u j _).mpr ?_,hrest⟩
    rw [he]
    exact hy j
end Chart
variable [DecidableEq ι]

def originalTail (P : ι → Point p A) (D : Data ι) (W : ι → A) (n : ℕ) (S : ι → Quad A)
    (a k : ι → ℕ) : List ι → ℝ
  | [] => 0
  | i::M => D.discount i * (∑ r, sInf (originalTailValues P W n S a k i r)) +
      originalTail P D W n S a (TailChart.bump k i) M

theorem Chart.original_tail (C : Chart P n S T a) (k : ι → ℕ) (M : List ι) :
    originalTail P D W n S a k M = TailChart.original P D n W (powers n T) k M := by
  induction M generalizing k with
  | nil => rfl
  | cons i M ih =>
    rw [originalTail,TailChart.original,ih]
    simp only [C.tail_eq]

variable [Fintype ι]
/-- Both phases use the starting columns only. The lists specify just
which slot is visited next. Every minimum ranges over the original
integral lattice subject to the previous vanishing conditions. -/
theorem direct_schedule (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (n : ℕ) (he : Even n) (S : ι → Quad A)
    (h : ∀ i, VExact p.val ((P i).θ (S i).det) (2*weight P W i))
    (a t : ι → ℕ) (ht : ∀ i, a i ≤ 2*t i)
    (L M : List ι) (hL : ∀ i, L.count i = a i)
    (hM : ∀ i, M.count i = Orders.offset n (a i) (t i)) :
    originalBlocks P D W n S 0 L + originalTail P D W n S a 0 M =
      Orders.J n * (originalBlocks P D W 1 S 0 L - D.C (fun i => (a i:ℝ))/2) +
        (n+1:ℝ) * D.C (fun i => (n:ℝ)*t i) := by
  obtain ⟨C⟩ := Chart.whole D W hc h L n
  have ha : (fun i => L.count i) = a := funext hL
  rw [ha] at C
  have hT := (walk P D W hw hc n S 0 0 L (initial P D W S h)).1
  have hN := start_suffix P D W hw n he _ _ hT
  rw [C.original_tail D W,TailChart.original_eq D W hw hc
      (TailChart.start P n (powers n (endState P S L))) _ hN]
  exact original_schedule D W hw hc n he S h a t ht L M hL hM

end
end Global366.SymStep
#print axioms Global366.SymStep.Chart.full_eq
#print axioms Global366.SymStep.Chart.tail_eq
#print axioms Global366.SymStep.direct_schedule
