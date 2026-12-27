import RealSum

/-! Local data from the one-mark application. The chart uses the
actual place and its given flag. The correction is forced by the norm
of the original pair, even when that norm exceeds one. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {v : PPlace K p.val} {t : Test p} {T : Family K}

def RepresentsTest (B : AtPrime p K e n) (x y : K) (v : PPlace K p.val) (t : Test p) : Prop :=
  B.ring = prism p ∧ B.weight = t.w * Real.log p.val ∧
  ∃ A : ℂ_[p], Global366.Chart p (atPlace p v x) (atPlace p v y) t.f t.s A ∧
    ∀ j i, aeval ((B.rows j).generator i) ((B.rows j).polynomials i).a = A ∧
            aeval ((B.rows j).generator i) ((B.rows j).polynomials i).b = A*t.s

omit [IsGalois ℚ K] in
def branches (p : Nat.Primes) (K : Type) [Field K] [NumberField K] :
    Fin (Module.finrank ℚ K) ≃ Fontaine.Branch p K :=
  (Fintype.equivFinOfCardEq ((Fontaine.branch_card p K).trans (RingOfIntegers.rank K))).symm

variable (B : AtPrime p K e n)
theorem old_units (hb : RepresentsTest B x y v t) (u : ℝ) :
    shift p B.weight u = u*t.w := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  rw [shift,hb.2.1,mul_div_cancel_right₀ _ (Real.log_pos hp).ne']

theorem mark_content (hb : RepresentsTest B x y v t) (j : Fin B.count) (i : Fin 8) :
    Real.log p.val * ord p (coordinate (B.rows j).model i) = -logSize p v x y := by
  obtain ⟨A,ha,h⟩ := hb.2.2
  have hs : ‖t.s‖ ≤ 1 := by simpa only [VBound,neg_zero,Real.rpow_zero] using ha.2.1
  have hn : ‖A*t.s‖ ≤ ‖A‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hs
  rw [mul_comm,coordinate_ord,(h j i).1,(h j i).2,max_eq_left hn,logSize,
    ← norm_atPlace,← norm_atPlace,chart_content ha]

def gainAt := G B.rows B.cell B.weight
def powerAt := vol p (Sₙ B.rows B.cell B.weight n) / e
def placesGain (Y : System K e n) (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight * gainAt (Y p v)
def placesPower (Y : System K e n) (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight * powerAt (Y p v)

def RepresentsFamily (Y : System K e n) (x y : K) (T : Family K) :=
  ∀ p v, RepresentsTest (Y p v) x y v (T p v)
end
end Global366.RealLocal

#print axioms Global366.RealLocal.mark_content
#print axioms Global366.RealLocal.old_units
