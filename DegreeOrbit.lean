import DegreeCount
import DegreePair

/-! Eight projective comparisons suffice for a fixed coefficient.
The transformation uses all the given finite places simultaneously.
There is no irreducibility assumption on the octic or its fibres. -/
namespace Global366
open Read366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {E : Type} [Field E] [NumberField E] {Z W u v : E} {A : ℤ}

theorem rotate_cover (hz : Z^2+Z+1=0) (u : E) :
    MotionPair (1-u) (Z-Z^2*u) (1-Z*u) (Z-Z^2*(Z*u)) := by
  have hc : Z^3=1 := by linear_combination (Z-1)*hz
  have hr : (Z^2)^3=1 := by rw [← pow_mul,mul_comm 2, pow_mul,hc,one_pow]
  rw [show 1-Z*u=Z^2*(Z-Z^2*u) by linear_combination (Z*u-1)*hc,
      show Z-Z^2*(Z*u)=Z^2*(-((1-u)+(Z-Z^2*u))) by linear_combination (Z-Z^2*u)*hz]
  exact (MotionPair.turn _ _).trans (MotionPair.scale _ _ hr)

theorem rotate_cube (hz : Z^2+Z+1=0) (hv : v^3=u^3) :
    MotionPair (1-u) (Z-Z^2*u) (1-v) (Z-Z^2*v) := by
  have hc : Z^3=1 := by linear_combination (Z-1)*hz
  have hf : (v-u)*(v-Z*u)*(v-Z*(Z*u))=0 := by
    linear_combination hv + (-u*v^2+u^2*v)*hz + (u^2*v-u^3)*hc
  rcases mul_eq_zero.mp hf with h|h
  · rcases mul_eq_zero.mp h with g|g
    · rw [sub_eq_zero.mp g]
      exact MotionPair.refl _ _
    · rw [sub_eq_zero.mp g]
      exact rotate_cover hz u
  · rw [sub_eq_zero.mp h]
    exact (rotate_cover hz u).trans (rotate_cover hz (Z*u))

theorem reflect_cover (hz : Z^2+Z+1=0) (hw : W^2+W+1=0) (u : E) :
    MotionPair (1-u) (Z-Z^2*u) (1-u) (W-W^2*u) := by
  have h : (W-Z)*(W+Z+1)=0 := by linear_combination hw-hz
  rcases mul_eq_zero.mp h with h|h
  · rw [sub_eq_zero.mp h]
    exact MotionPair.refl _ _
  · rw [show W-W^2*u = -((1-u)+(Z-Z^2*u)) by
      linear_combination (1+u)*h - u*hz - u*hw]
    exact MotionPair.flip _ _

theorem octet_transfer {e : E →ₐ[ℚ] ℂ} {S : Finset Nat.Primes} {T : Family E}
    (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u = 0)
    (hn : Nonreal e (1-u) (Z-Z^2*u)) (ho : Off S (1-u) (Z-Z^2*u))
    (ht : admissible S (1-u) (Z-Z^2*u) T) :
    ∃ v ∈ octet E A, ∃ U : Family E,
      (fixedZ E)^2+fixedZ E+1=0 ∧ FullPoly (A:E) v = 0 ∧
      Nonreal e (1-v) (fixedZ E-(fixedZ E)^2*v) ∧
      Off S (1-v) (fixedZ E-(fixedZ E)^2*v) ∧
      admissible S (1-v) (fixedZ E-(fixedZ E)^2*v) U ∧
      gain S U = gain S T ∧
      height S (1-v) (fixedZ E-(fixedZ E)^2*v) = height S (1-u) (Z-Z^2*u) := by
  obtain ⟨v,hv,he,hc⟩ := octet_spec hu
  have hw := fixedZ_spec hz
  have hm := (rotate_cube hz hc).trans (reflect_cover hz hw v)
  obtain ⟨U,hU⟩ := hm.transport hn ho ht
  exact ⟨v,hv,U,hw,he,hU⟩
end
end Global366
#print axioms Global366.rotate_cube
#print axioms Global366.reflect_cover
#print axioms Global366.octet_transfer
