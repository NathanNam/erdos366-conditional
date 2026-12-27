import PivotBasis
import PivotStep
import PivotMean
import PivotDet

/-! A common column operation updates all slots at once. A state stores
the cleared rank-two rows after removing the attained powers of the
local generator from the first row. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {A ι : Type} [CommRing A]

structure Quad (A : Type) where
  a : A
  b : A
  c : A
  d : A

namespace Quad
def det (T : Quad A) := T.a*T.d - T.b*T.c
def compose (T H : Quad A) : Quad A :=
  ⟨T.a*H.a+T.b*H.c,T.a*H.b+T.b*H.d,T.c*H.a+T.d*H.c,T.c*H.b+T.d*H.d⟩
def scale (T : Quad A) (z : A) : Quad A := ⟨T.a*z,T.b,T.c*z,T.d⟩
def liftRow (T : Quad A) (z : A) : Quad A := ⟨z*T.a,z*T.b,T.c,T.d⟩

theorem det_comp (T H : Quad A) : (T.compose H).det = T.det * H.det := by
  unfold compose det
  dsimp only
  ring
theorem det_scale (T : Quad A) (z : A) : (T.scale z).det = T.det*z := by
  simp only [scale,det]
  ring
theorem det_lift (T : Quad A) (z : A) : (T.liftRow z).det = z*T.det := by
  simp only [liftRow,det]
  ring

def Aligned (P : Point p A) (T H : Quad A) (B : Quad A) : Prop :=
  H.det = 1 ∧ P.θ (T.compose H).b = 0 ∧
  (∀ x y, ‖P.θ (T.a*x+T.b*y)‖ ≤ ‖P.θ (T.compose H).a‖) ∧
  B.liftRow P.ξ = T.compose (H.scale P.ξ)

theorem align_exists (P : Point p A) (T : Quad A) (hd : P.θ T.det ≠ 0) :
    ∃ H B, Aligned P T H B := by
  obtain ⟨e,f,g,h,he,hf,_,hm,_⟩ := align P T.a T.b T.c T.d hd
  obtain ⟨t,ht⟩ := (P.ker _).mp hf
  refine ⟨⟨e,f,g,h⟩,⟨T.a*e+T.b*g,t,T.c*(e*P.ξ)+T.d*(g*P.ξ),T.c*f+T.d*h⟩,
    he,hf,hm,?_⟩
  simp only [liftRow,compose,scale,ht]
  congr 1
  ring

theorem choices (P : Point p A) (T : Quad A) :
    ∃ u : Quad A × Quad A, P.θ T.det ≠ 0 → Aligned P T u.1 u.2 := by
    by_cases h : P.θ T.det ≠ 0
    · obtain ⟨H,B,ha⟩ := align_exists P T h
      exact ⟨(H,B),fun _ => ha⟩
    · exact ⟨(T,T),fun hd => (h hd).elim⟩

def choice (P : Point p A) (T : Quad A) : Quad A × Quad A :=
  Classical.choose (choices P T)

theorem choice_spec {P : Point p A} {T : Quad A} (h : P.θ T.det ≠ 0) :
    Aligned P T (choice P T).1 (choice P T).2 := by
  unfold choice
  exact Classical.choose_spec (choices P T) h

theorem det_reset {P : Point p A} {T H B : Quad A} (h : Aligned P T H B) : B.det = T.det := by
  have he := congrArg det h.2.2.2
  rw [det_lift,det_comp,det_scale,h.1,one_mul,mul_comm T.det] at he
  exact P.reg he

end Quad

variable [DecidableEq ι] (P : ι → Point p A)
def update (T : ι → Quad A) (i j : ι) : Quad A :=
  let u := Quad.choice (P i) (T i)
  if j = i then u.2 else (T j).compose (u.1.scale (P i).ξ)

/-- The very same integral basis update is applied at every slot.
At the active slot we strip one additional power from the first row. -/
theorem update_basis (T : ι → Quad A) (i : ι) (hd : (P i).θ (T i).det ≠ 0) :
    ∃ H : Quad A, H.det = 1 ∧
      (∀ j, (update P T i j).liftRow (if j=i then (P i).ξ else 1) =
        (T j).compose (H.scale (P i).ξ)) ∧
      ∀ (n k : ℕ) (u : ℕ → A),
       (∀ r ≤ n, (P i).ξ^(r*(k+1)) ∣
          applyRow n (residual (P i) n k (T i).a (T i).b (T i).c (T i).d) r u) ↔
       ∃! v, transform n (H.a*(P i).ξ) H.b (H.c*(P i).ξ) H.d v = u := by
  have he := Quad.choice_spec hd
  refine ⟨(Quad.choice (P i) (T i)).1,he.1,?_,fun n k u => ?_⟩
  · intro j
    by_cases h : j=i
    · subst j
      simpa only [update,ite_true] using he.2.2.2
    · simp only [update,ite_eq_right h,Quad.liftRow,one_mul]
  · exact raw_kernel_basis _ _ _ _ _ _ _ _ _ _ _ hd he.1 he.2.1 u

theorem update_det (T : ι → Quad A) (i j : ι) (hd : (P i).θ (T i).det ≠ 0) :
    (update P T i j).det = (T j).det * (if j=i then 1 else (P i).ξ) := by
  have he := Quad.choice_spec hd
  unfold update
  by_cases h : j = i
  · subst j
    simpa only [ite_true,mul_one] using Quad.det_reset he
  · simp only [ite_eq_right h,Quad.det_comp,Quad.det_scale,he.1,one_mul]

end
end Global366.SymStep
#print axioms Global366.SymStep.update_basis
#print axioms Global366.SymStep.update_det
