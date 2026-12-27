import BriefKernel
import BriefSeries

/-! The scalar comparison at cutoff 192 with both integral kernels and
the full prime series. This file does not assert the transfer estimate. -/
namespace Global366.Fixed
open Finset Real MeasureTheory Orders Read366 Profile366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def intervalB : ℝ := ∑ m ∈ range 191,
  value m * ∫ r in x (m+2)..x (m+1), r⁻¹
def intervalR : ℝ := ∑ m ∈ range 191,
  value m * ∫ _ in x (m+2)..x (m+1), (1:ℝ)
def WQ : ℝ := intervalA + intervalB * intervalR - ∑' p : Nat.Primes, localContact p

theorem intervalB_eq : intervalB = cellB := by
  unfold intervalB cellB cellSum
  apply sum_congr rfl
  intro m _
  have ha : 0 < x (m+2) := by unfold x; positivity
  have hb : 0 < x (m+1) := by unfold x; positivity
  rw [integral_inv_of_pos ha hb,log_div hb.ne' ha.ne']
  simp only [x,one_div,log_inv]

theorem intervalR_eq : intervalR = cellR := by
  simp only [intervalR,cellR,cellSum,intervalIntegral.integral_const,smul_eq_mul,mul_one]

theorem source_eq : WQ = W := by
  rw [WQ,intervalB_eq,intervalR_eq,intervalA_eq,all_contacts.tsum_eq,W_cells,cellEnergy]

theorem source_limit : WQ ≤ 0.0039725 := source_eq ▸ energy

theorem finite_trace :
    (∀ u : ℝ, 0 < u → (orderAt (1/u) : ℝ)/2 ≤ Trace.cut 192 u) ∧
    (∀ u : ℝ, 0 ≤ Trace.cut 192 u ∧ Trace.cut 192 u ≤ 2) ∧
    (∀ u : ℝ, Trace.cut 192 u ≠ 0 → 1 ≤ u ∧ u < 192) ∧ WQ < 0.004 := by
  rw [source_eq]
  exact trace192

theorem source_budget {n e : ℕ} {disp res gamma met : ℝ}
    (hn : 0 < n) (he : 0 < e)
    (herr : disp + res + gamma + met ≤ 0.027165 * (e * J n)) :
    (n+1:ℝ)*n^2/J n * WQ + (disp + res + gamma + met)/(e*J n) < 0.051 :=
  (Budget.uniform_budget hn he source_limit (by norm_num) herr).trans_eq (by norm_num)

/-- A transfer at one admissible mark and a four-error estimate would
suffice at this mark. Proving these premises is the remaining work. -/
theorem from_transfer {E : Type} [Field E] [NumberField E] {x y : E} {T : Family E}
    {n e : ℕ} {disp res gamma met : ℝ}
    (hn : 0 < n) (he : 0 < e)
    (herr : disp + res + gamma + met ≤ 0.027165 * (e * J n))
    (htransfer : (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + (n+1:ℝ)*n^2/J n * WQ +
        (disp + res + gamma + met)/(e*J n)) :
    (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + 0.051 :=
  Budget.apply_transfer_budget hn he source_limit (by norm_num) (by norm_num) herr htransfer

end
end Global366.Fixed
#print Global366.Fixed.WQ
#print axioms Global366.Fixed.source_eq
#print axioms Global366.Fixed.source_limit
#check Global366.Fixed.finite_trace
#print axioms Global366.Fixed.finite_trace
#print axioms Global366.Fixed.source_budget
#check Global366.Fixed.from_transfer
#print axioms Global366.Fixed.from_transfer
