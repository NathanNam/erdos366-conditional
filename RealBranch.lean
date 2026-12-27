import RealExtend

/-! Extend the S cost directly from its own rational pivots.
The correction does not enter the definition. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {σ : Fin e ≃ Fontaine.Branch p K}
variable (R : Constants K σ s Q) (X : Model F s Q d)

def listS (L : Schedule n) : ℝ → ℝ :=
  extendQ (fun r => (R.extRows X (valid F r) n).cost 0 L)

def penalty (p : Nat.Primes) (a : Fin 8 × Fin (n+1) → ℕ) :=
  ∑ i, 1/(p.val:ℝ)^i.1.val * (a i:ℝ)^2

theorem list_change (L : Schedule n) (a : Fin 8 × Fin (n+1) → ℕ)
    (ha : ∀ i, a i ≤ d) (hl : ∀ i, L.count i = a i) (x : ℝ) :
    listS R X L x = (e:ℝ)*listA X L x + ord p (discr K : ℂ_[p])/2 * penalty p a := by
  refine congrFun (extendQ_eq (f:=fun y => (e:ℝ)*listA X L y +
    ord p (discr K : ℂ_[p])/2 * penalty p a)
    ((continuous_const.mul (listA_lip X L).continuous).add continuous_const) ?_) x
  intro r
  rw [listA_cast]
  exact (modelExtension_finite (numberFrame F K σ) X (valid F r) n (R.Y F) (R.D F)
    (R.den_ne F) (R.agrees X) a ha L hl).2.2.symm

theorem listS_spec (L : Schedule n) (ha : ∀ i, L.count i ≤ d)
    (hq : 0 ≤ q) (hU : RationalShift F q U) :
    listS R X L q = (R.extRows X hU n).cost 0 L := by
  rw [list_change R X L _ ha (fun _ => rfl),listA_spec X L hq hU]
  exact (modelExtension_finite (numberFrame F K σ) X hU n (R.Y F) (R.D F)
    (R.den_ne F) (R.agrees X) _ ha L (fun _ => rfl)).2.2.symm

theorem listS_lip (L : Schedule n) (ha : ∀ i, L.count i ≤ d) :
    LipschitzWith ((e:NNReal)*slope L) (listS R X L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [list_change R X L _ ha (fun _ => rfl),list_change R X L _ ha (fun _ => rfl),
    Real.dist_eq,add_sub_add_right_eq_sub,← mul_sub,abs_mul,Nat.abs_cast,← Real.dist_eq]
  simp only [NNReal.coe_mul,NNReal.coe_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((listA_lip X L).dist_le_mul x y) (Nat.cast_nonneg _)

end
end Global366.RealLocal

#print axioms Global366.RealLocal.list_change
#print axioms Global366.RealLocal.listS_spec
#print axioms Global366.RealLocal.listS_lip
