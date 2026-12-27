import RealBranch
import RealSelect

/-! Four extensions of actual rational pivot sums. All four use
the same two schedules throughout each profile. -/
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

def baseA (u : ℝ) := listA X (basic X (pattern p u))
def powerA (n : ℕ) (u : ℝ) := listA X (power X n (pattern p u))
def baseS (u : ℝ) := listS R X (basic X (pattern p u))
def powerS (n : ℕ) (u : ℝ) := listS R X (power X n (pattern p u))

theorem schedules_compared (he : Even n) (hd : max 2 (3*n) ≤ d) {u : ℝ}
    (hu : 1 ≤ u) (hU : RationalShift F q U) :
    Compared R X hU n u (basic X (pattern p u)) (power X n (pattern p u)) := by
  obtain ⟨hl,ha⟩ := basic_spec X hu hU
  obtain ⟨hm,hb⟩ := power_spec X n hu hU
  obtain ⟨h1,h2,hlow⟩ := base_comparison R X hU (le_trans (le_max_left _ _) hd) u _ hl
  obtain ⟨h3,h4,hhigh⟩ := R.comparison X hU he (le_trans (le_max_right _ _) hd) hu _ hm
  rw [ha] at hlow
  rw [hb] at hhigh
  refine ⟨hl,hm,h1,h3,h2,h4,ha,hb,hlow,hhigh,?_⟩
  rw [hlow,hhigh,contact_change,contact_change,square_mass,X.formula hU n he u hu]
  unfold low high
  ring

theorem real_symmetric (he : Even n) {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    powerA X n u x =
      Orders.J n * (baseA X u x - (fontaineData p 8).C (low p u)/2) +
        (n+1:ℝ)*(fontaineData p 8).C (high p u n) := by
  refine congrFun (extendQ_eq (f:=fun y =>
    Orders.J n * (baseA X u y - (fontaineData p 8).C (low p u)/2) +
      (n+1:ℝ)*(fontaineData p 8).C (high p u n))
    ((continuous_const.mul (((listA_lip X (basic X (pattern p u))).continuous).sub
      continuous_const)).add continuous_const) ?_) x
  intro r
  unfold baseA rationalA
  rw [listA_cast,(basic_spec X hu (valid F r)).2,(power_spec X n hu (valid F r)).2]
  exact (X.formula (valid F r) n he u hu).symm

theorem change_base (hd : 2 ≤ d) {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    baseS R X u x = (e:ℝ)*baseA X u x + ord p (discr K : ℂ_[p])/2 * mass p (low p u) := by
  have h := basic_spec X hu (valid F 0)
  have hm : penalty p (baseOrders p u) = mass p (low p u) := base_sq X (valid F 0) u
  rw [baseS,baseA,list_change R X _ _ (fun i => (base_depth p u i).trans hd) h.1,hm]

theorem change_power (he : Even n) (hd : 3*n ≤ d) {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    powerS R X n u x = (e:ℝ)*powerA X n u x + ord p (discr K : ℂ_[p])/2 * squares p u n := by
  have h := power_spec X n hu (valid F 0)
  have hm : penalty p (profile p u n) = squares p u n := model_squares X (valid F 0) he hu
  rw [powerS,powerA,list_change R X _ _ (fun i => (depth p hu he i).trans hd) h.1,hm]

theorem real_branch (he : Even n) (hd : max 2 (3*n) ≤ d) {u : ℝ} (hu : 1 ≤ u) (x : ℝ) :
    powerS R X n u x =
      Orders.J n * (baseS R X u x - branchContact F K σ (low p u)/2) +
        (n+1:ℝ)*branchContact F K σ (high p u n) := by
  rw [change_base R X ((le_max_left ..).trans hd) hu,
    change_power R X he ((le_max_right ..).trans hd) hu,
    contact_change,contact_change,square_mass,real_symmetric X he hu]
  ring

end
end Global366.RealLocal

#print axioms Global366.RealLocal.schedules_compared
#print axioms Global366.RealLocal.real_symmetric
#print axioms Global366.RealLocal.change_base
#print axioms Global366.RealLocal.change_power
#print axioms Global366.RealLocal.real_branch
