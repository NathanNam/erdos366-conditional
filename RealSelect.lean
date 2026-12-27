import RealProfile
import RealSchedule
import RealList

/-! Choose lists by the finite profile alone. All chosen lists satisfy
the depth bound, including the default for unattained profiles. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open scoped Classical

def rep (p : Nat.Primes) (a : Pattern) : ℝ :=
  if h : ∃ u : ℝ, 1 ≤ u ∧ pattern p u = a then h.choose else 1

theorem rep_ge (p : Nat.Primes) (a : Pattern) : 1 ≤ rep p a := by
  unfold rep
  split
  · rename_i h
    exact h.choose_spec.1
  · exact le_rfl

theorem rep_eq {u : ℝ} (hu : 1 ≤ u) :
    levels p (rep p (pattern p u)) = levels p u ∧
    traceLevels p (rep p (pattern p u)) = traceLevels p u := by
  have h : ∃ v : ℝ, 1 ≤ v ∧ pattern p v = pattern p u := ⟨u,hu,rfl⟩
  rw [rep,dite_eq_left h]
  exact Prod.mk.inj h.choose_spec.2

variable (X : Model F s Q d)
def basic (a : Pattern) : Schedule 1 := (uniform_base X (rep p a)).choose
def power (n : ℕ) (a : Pattern) : Schedule n := (uniform_power X n (rep p a)).choose

theorem basic_depth (a : Pattern) (i : Fin 8 × Fin (1+1)) :
    (basic X a).count i ≤ 2 := by
  rw [basic,(uniform_base X _).choose_spec.1]
  exact base_depth p _ _

theorem power_depth (he : Even n) (a : Pattern) (i : Fin 8 × Fin (n+1)) :
    (power X n a).count i ≤ 3*n := by
  rw [power,(uniform_power X n _).choose_spec.1]
  exact depth p (rep_ge p a) he i

theorem basic_spec {u : ℝ} (hu : 1 ≤ u) (hU : RationalShift F q U) :
    (∀ i, (basic X (pattern p u)).count i = baseOrders p u i) ∧
    (modelRows X hU 1).cost 0 (basic X (pattern p u)) = X.baseCost U u := by
  obtain ⟨ha,_⟩ := rep_eq (p:=p) hu
  unfold basic
  constructor
  · intro i
    rw [(uniform_base X _).choose_spec.1,baseOrders,ha]
    rfl
  · rw [(uniform_base X _).choose_spec.2 hU]
    simp only [Model.baseCost,L192,ha]

theorem power_spec (n : ℕ) {u : ℝ} (hu : 1 ≤ u) (hU : RationalShift F q U) :
    (∀ i, (power X n (pattern p u)).count i = profile p u n i) ∧
    (modelRows X hU n).cost 0 (power X n (pattern p u)) = X.total U n u := by
  obtain ⟨ha,ht⟩ := rep_eq (p:=p) hu
  unfold power
  constructor
  · intro i
    rw [(uniform_power X n _).choose_spec.1,profile,ha,ht]
    rfl
  · rw [(uniform_power X n _).choose_spec.2 hU]
    simp only [Model.total,L192,M192,ha,ht]

end
end Global366.RealLocal

#print axioms Global366.RealLocal.basic_spec
#print axioms Global366.RealLocal.power_spec
