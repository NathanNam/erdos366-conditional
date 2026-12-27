import GainSeries
import GainMetric

/-! The symmetric-block inequality left after removing scalar blocks.
The arithmetic identity and equivalence below do not prove this inequality.
Both use the integrated pivot totals, with no assumption equating the two gains. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {v : PPlace K p.val} {t : Test p} {T : Family K} {n e : ℕ}

variable (Y : System K (Module.finrank ℚ K) n)

def lhs (Y : System K (Module.finrank ℚ K) n) :=
  (Module.finrank ℚ K:ℝ) * ∑' p, placesPower Y p

def rhs (x y : K) (T : Family K) (n : ℕ) : ℝ :=
  let e : ℝ := Module.finrank ℚ K
  let Δ := n * Fixed.intervalR
  let B := e * (n+1:ℝ) * (n * Fixed.intervalB)
  let target := e * (factor n * Fixed.intervalA + Orders.J n/2 * Asource)
  e * (∑' p, metricFlags T n p) + (metricInfinity x y n (fun _ _ _ => 0) - e * Δ * gram n) +
    Δ * B + target + e * fieldDisc K / 2 * squareIntegral n

def charge (T : Family K) := ∑' p, (sourceGain T p - sourceCost T p)
def allowance (x y : K) := Rsource * projective x y + Asource/2

theorem cancellation (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (he : Even n) :
    lhs Y - rhs x y T n =
      (Module.finrank ℚ K:ℝ) * Orders.J n * (charge T - allowance x y) -
        (Module.finrank ℚ K:ℝ) * factor n * Fixed.WQ := by
  have hs : charge T = (∑' p, sourceGain T p) - totalCost T :=
    ((gain_summable h ht).hasSum.sub (cost_sum ht)).tsum_eq
  simp only [lhs,rhs,metricInfinity_eq,metricFlags_eq,(power_hasSum Y h ht hy he).tsum_eq,(flags_sum ht n).tsum_eq,
    infinity_eq x y he,hs,allowance,projective,Fixed.WQ,RealLocal.factor]
  ring

theorem transfer_iff (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (hn : 0 < n) (he : Even n) (ε : ℝ) :
    lhs Y ≤ rhs x y T n + ε ↔
      charge T ≤ allowance x y + factor n/Orders.J n * Fixed.WQ +
        ε / (Module.finrank ℚ K * Orders.J n) := by
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  rw [← sub_le_iff_le_add',cancellation Y h ht hy he]
  conv_rhs => rw [← mul_le_mul_iff_right₀ (mul_pos hd hj)]
  have heq : (Module.finrank ℚ K * Orders.J n) *
      (allowance x y + factor n/Orders.J n * Fixed.WQ +
        ε / (Module.finrank ℚ K * Orders.J n)) =
    Module.finrank ℚ K * Orders.J n * allowance x y + Module.finrank ℚ K * factor n * Fixed.WQ + ε := by
    field_simp
  rw [heq,mul_sub]
  constructor <;> intro ha <;> linarith only [ha]

end
end Global366.GainLink
#print axioms Global366.GainLink.cancellation
#check Global366.GainLink.transfer_iff
#print axioms Global366.GainLink.transfer_iff
