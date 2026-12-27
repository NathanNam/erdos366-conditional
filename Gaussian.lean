import GaussianCells
import GaussianMark

/-! The Gaussian test of the one-mark comparison. E need not be Galois.
Neither the spectral comparison nor a scan occurs among the premises. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {i : E}

theorem gaussianPeak (hi : i^2 = -1) : peak 1 i ≤ 11/60 * Real.log 2 :=
  gaussianPeakOfTwo hi (fun hp hj ht => gaussianBinary hp hj ht)

theorem gaussianSlack (hi : i^2 = -1) :
    peak 1 i + 3/2000 ≤ mass * projective 1 i + (Asource + Profile366.contact)/2 := by
  rw [gaussianArch hi,mass,Asource_eq,Profile366.contact]
  linarith only [gaussianPeak hi,fee_lower,Spectral93.log_three.2,Real.log_two_gt_d9]

theorem gaussianMark (hi : i^2 = -1) : markBound 1 i :=
  gaussianMarkOfTwo hi (fun hp hj ht => gaussianBinary hp hj ht)

theorem gaussianEstimate (hi : i^2 = -1) (T : Family E) (ht : Wdata 1 i T) :
    estimate 1 i T := (mark_iff (gaussianNonrational hi)).mp (gaussianMark hi) T ht

theorem gaussianSource (hi : i^2 = -1) (T : Family E) (ht : Wdata 1 i T)
    (D₀ : Gains E) (hm : ∀ p v, LocalMinimum (T p v) (D₀ p v)) :
    ∃ G : ℝ, HasSum (fun p : Nat.Primes => ∑ v : PPlace E p.val,
          v.place.weight * (D₀ p v - Cprime p/2)) G ∧
        G + 3/2000 ≤ Rsource * projective 1 i + Asource/2 +
          ∑' p : Nat.Primes, ∑ v : PPlace E p.val, v.place.weight *
            ((T p v).w * Real.log p.val * max (flagHeight (T p v).f) (-Bsource/2)) := by
  have h := gaussianNonrational hi
  have he : D₀ = fun p v => D (T p v) * Real.log p.val :=
    funext fun p => funext fun v => (localMinimum_iff (ht.1 p v) _).mp (hm p v)
  subst D₀
  refine ⟨_,(gain_summable h ht).hasSum,?_⟩
  obtain ⟨U,-,-,eq,hm'⟩ := best_mark h
  have hb := hm' T ht
  have hs := gaussianSlack hi
  rw [eq] at hs
  rw [Rsource_eq]
  unfold score totalCost sourceCost at hb hs
  linarith only [hs,hb]

end
end Global366
#check Global366.gaussianSource
#print axioms Global366.gaussianPeak
#print axioms Global366.gaussianSlack
#print axioms Global366.gaussianMark
#print axioms Global366.gaussianEstimate
#print axioms Global366.gaussianSource
