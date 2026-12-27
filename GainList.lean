import GainState
import GainDual

/-! Match an arbitrary list of slot indices with the degree-one schedule.
Only row index one is requested, with multiplicity equal to the order. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ}
  (X : Model F s Q d)

structure ChartRow (s : Fin 8 → ℂ_[p]) (Q : Fin 8 → Quad ℚ[X]) (z : ℂ_[p]) : Prop where
  small : VBound p.val z 0
  repr : ∃ a : ℂ_[p], a ≠ 0 ∧
    ∀ i, aeval (s i) (Q i).a = a ∧ aeval (s i) (Q i).b = a*z

def actualLink (h : ChartRow s Q z) (hU : RationalShift F q U) : Link F z U where
  rows := modelRows X hU 1
  scale := fun j => coordinate X j.1
  indep := model_independent X hU 1
  nonzero := fun j => coordinate_ne X j.1
  shift := fun j => (hU.2 j).ne
  slot := fun _ => rfl
  lift := by
    obtain ⟨a,ha,he⟩ := h.repr
    have hz : ‖z‖ ≤ 1 := by simpa only [VBound,neg_zero,Real.rpow_zero] using h.small
    exact fun i => dual_read X i hU hz ha (he i).1 (he i).2

theorem counted (L : List (Fin 8)) (r : Key) :
    (L.map key).count r = r.2.val * L.count r.1 := by
  rcases r with ⟨i,j⟩
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.count_cons,ih,List.count_cons]
    fin_cases j <;> simp [key,beq_iff_eq]

theorem primitive_order (L M : Schedule 1) (h : ∀ i, L.count i = M.count i) :
    primitiveList X L = primitiveList X M := by
  have h' : adjust X L = adjust X M := by
    unfold adjust
    simp_rw [h]
  rw [primitive_eq,primitive_eq,orderA X L M h,h']

theorem choose_list {u : ℝ} (hu : 1 ≤ u) (L : List (Fin 8))
    (hL : ∀ i, L.count i = levels p u i) :
    primitiveList X (basic X (pattern p u)) = primitiveList X (L.map key) := by
  apply primitive_order
  intro r
  rw [(basic_spec X hu (valid F 0)).1,counted,hL,baseOrders,target,Pi.zero_apply,add_zero]

theorem primitive_cont (L : Schedule 1) : Continuous (primitiveList X L) := by
  rw [primitive_eq]
  exact (listA_lip _ _).continuous.sub continuous_const

theorem primitive_empty (x : ℝ) : primitiveList X [] x = 0 := by
  have he : listA X (n:=1) [] = fun _ => 0 :=
    extendQ_eq continuous_const (fun _ => rfl)
  simp [primitive_eq,he,adjust]
end
end Global366.GainLink
#print axioms Global366.GainLink.actualLink
#print axioms Global366.GainLink.choose_list
#print axioms Global366.GainLink.primitive_empty
