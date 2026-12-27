import GainArch
import GainArchAvg
import GainTrace

/-! Average the explicit logarithmic monomial formula over embeddings
and Galois slots and integrate the positive-frequency levels. -/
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

open MeasureTheory

def piece (x y : K) (n : ℕ) (g : K ≃ₐ[ℚ] K) (u : ℝ) :=
  archAvg x y g.symm (levelsLog n (orderAt (1/u)) (Trace.cut 192 u).toNat)

def infinity (x y : K) (n : ℕ) :=
  ∫ u in Set.Ico (1:ℝ) 192, (∑ g : K ≃ₐ[ℚ] K, piece x y n g u)/u^2

omit [IsGalois ℚ K] in
theorem piece_eq (x y : K) (he : Even n) (g : K ≃ₐ[ℚ] K) {u : ℝ} (hu : 0 < u) :
    piece x y n g u = Orders.J n * orderProfile u * archMean x y +
      (n:ℝ) * traceProfile u * gram n := by
  have ha : orderAt (1/u) ≤ 2 := by unfold orderAt; split_ifs <;> decide
  have ht := Trace.cut_bounds 192 u
  have hm := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192) hu
  have ht' : (Trace.cut 192 u).toNat ≤ 2 := by omega
  have hm' : orderAt (1/u) ≤ 2*(Trace.cut 192 u).toNat := by omega
  have h := funext (levelsLog_eq he ha ht' hm')
  have heq : ((Trace.cut 192 u).toNat : ℝ) = (Trace.cut 192 u : ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg ht.1]
  rw [piece,h,archAvg_affine,orderProfile,traceProfile,heq]

def weightedLog (x y : K) (n : ℕ) (u : ℝ) :=
  (∑ g : K ≃ₐ[ℚ] K, piece x y n g u)/u^2

theorem weightedLog_eq (x y : K) (he : Even n) :
    Set.EqOn (weightedLog x y n) (fun u =>
      (Module.finrank ℚ K * Orders.J n * archMean x y) * (orderProfile u / u^2) +
      (Module.finrank ℚ K * (n:ℝ) * gram n) * (traceProfile u / u^2)) (Set.Ico (1:ℝ) 192) := by
  intro u hu
  have hu' := zero_lt_one.trans_le hu.1
  unfold weightedLog
  simp_rw [fun g => piece_eq x y he g hu']
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]
  ring

theorem infinity_integrable (x y : K) (he : Even n) :
    IntegrableOn (weightedLog x y n) (Set.Ico (1:ℝ) 192) := by
  rw [integrableOn_congr_fun (weightedLog_eq x y he) measurableSet_Ico]
  exact (orderIntegrable.const_mul _).add (traceIntegrable.const_mul _)

theorem infinity_eq (x y : K) (he : Even n) :
    infinity x y n - Module.finrank ℚ K * (n * Fixed.intervalR) * gram n =
      Module.finrank ℚ K * Orders.J n * Rsource * archMean x y := by
  change (∫ u in Set.Ico (1:ℝ) 192, weightedLog x y n u) - _ = _
  rw [setIntegral_congr_fun measurableSet_Ico (weightedLog_eq x y he),
    integral_add (orderIntegrable.const_mul _) (traceIntegrable.const_mul _),
    integral_const_mul,integral_const_mul,orderIntegral,traceIntegral]
  ring

end
end Global366.GainLink
#print axioms Global366.GainLink.infinity_integrable
#print axioms Global366.GainLink.infinity_eq
