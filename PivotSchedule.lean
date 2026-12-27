import PivotWalk
import PivotPowerDet
import PivotSuffix
import PivotPrecision

/-! Finite-slot W10 for integral numerators and a common denominator
per slot. This is an identity for a specified order of local readings.
There are no hypotheses about the values of the pivots or their sums. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
variable (P : ι → Point p A) (D : Data ι) (W : ι → A)

def powers (n : ℕ) (T : ι → Quad A) (i : ι) :=
  powerMatrix n (T i).a (T i).b (T i).c (T i).d

private theorem half_even {n : ℕ} (he : Even n) :
    (((n*(n+1)/2 : ℕ)):ℝ) = (n:ℝ)*(n+1)/2 := by
  obtain ⟨k,rfl⟩ := he
  rw [show (k+k)*(k+k+1)/2 = k*(k+k+1) by
    rw [add_mul]; omega]
  push_cast
  ring

omit [DecidableEq ι] in
theorem start_suffix (hw : ∀ i, (P i).θ (W i) ≠ 0)
    (n : ℕ) (he : Even n) (T : ι → Quad A) (a : ι → ℝ) (h : Sound P D W T a)
    (i : ι) :
    VExact p.val (normalized P n W (powers n T) i).det
      ((n+1:ℝ) * D.z (fun j => (n:ℝ)/2 * a j) i) := by
  have hW : VExact p.val ((P i).θ (W i)) (weight P W i) := VExact.of_log (hw i)
  have hh := (((hW.pow n).inv).pow (n+1)).mul ((h i).pow (n*(n+1)/2))
  have hz : D.z (fun j => (n:ℝ)/2*a j) i = (n:ℝ)/2 * D.z a i := by
    rw [Data.z,Data.z,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [normalized,Matrix.det_smul,Fintype.card_fin,← show (P i).θ (powers n T i).det = ((powers n T i).map (P i).θ).det from (P i).θ.map_det _,
    powers,powerMatrix_det,map_pow,hz]
  rw [half_even he,Nat.cast_add,Nat.cast_one] at hh
  unfold Quad.det at hh
  convert hh using 1
  ring

def twoCost (T : ι → Quad A) (L : List ι) : ℝ :=
  D.pivots (readRank P W T L)
def powerCost (n : ℕ) (T : ι → Quad A) (L M : List ι) : ℝ :=
  readBlocks P D W n T 0 L + suffix P D n W (powers n (endState P T L)) M

/-- First process L, one rank-two reading and its degree-n block at a
time. Then process M, a full list at each occurrence. The column updates
are nonlinear in the input matrices, and no pivot is prescribed. -/
theorem schedule (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (n : ℕ) (he : Even n) (T : ι → Quad A)
    (h : ∀ i, VExact p.val ((P i).θ (T i).det) (2*weight P W i))
    (a t : ι → ℕ) (ht : ∀ i, a i ≤ 2*t i)
    (L M : List ι) (hL : ∀ i, L.count i = a i)
    (hM : ∀ i, M.count i = Orders.offset n (a i) (t i)) :
    powerCost P D W n T L M =
      Orders.J n * (twoCost P D W T L - D.C (fun i => (a i:ℝ))/2) +
        (n+1:ℝ) * D.C (fun i => (n:ℝ)*t i) := by
  obtain ⟨hT,hB⟩ := walk P D W hw hc n T 0 0 L (initial P D W T h)
  have ha : finish 0 L = fun i => (a i:ℝ) := by
    funext i
    simp [finish_count,hL]
  rw [ha] at hT
  have hN := start_suffix P D W hw n he _ _ hT
  rw [powerCost,hB,suffix_eq P D n W hw hc _ _ hN,twoCost]
  apply w10_counts D n a t _ M he ht _ hM
  rw [read_slots]
  exact hL

end
end Global366.SymStep
#print axioms Global366.SymStep.start_suffix
#check Global366.SymStep.schedule
#print axioms Global366.SymStep.schedule
