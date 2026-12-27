import PivotSource
import PivotOriginal

/-! The first row, after clearing both denominators, is independent
of the choice of lift through the two readings. This uses the common
dual-number value even when the nominal precision is zero. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes}

theorem scaled_input {A : Type} [CommRing A] (T : Quad A) (U : A) (u : ℕ → A) :
    applyRow 1 (mat 1 (T.scale (U^2))) 1 u = T.b*u 0 + (T.a*U^2)*u 1 := by
  simp [applyRow,mat,rho,entry,Quad.scale,sum_range_succ,Nat.choose]

theorem same_one (F : Fontaine p) {j d e : ℕ} {s : ℂ_[p]} {Q : Quad ℚ[X]}
    {x y : Lift93.B F} {V W : F.A} {T H : Quad F.A}
    (hx : SourceAt F j d s Q x V T) (hy : SourceAt F j e s Q y W H)
    (U : F.A) (u : ℕ → F.A) :
    F.ξ j ^ 2 ∣ applyRow 1 (mat 1 (T.scale (U^2))) 1 u * (W*U) -
      applyRow 1 (mat 1 (H.scale (U^2))) 1 u * (V*U) := by
  rw [scaled_input,scaled_input,← Lift93.shifted_zero,← Lift93.loc_incl]
  obtain ⟨xa,xb,_⟩ := hx.cleared
  obtain ⟨ya,yb,_⟩ := hy.cleared
  simp only [map_sub,map_add,map_mul,map_pow,xa,xb,ya,yb,
    loc_polynomial F j hx.preserves.1,loc_polynomial F j hy.preserves.1]
  ring

end
end Global366.SymStep
#print axioms Global366.SymStep.scaled_input
#print axioms Global366.SymStep.same_one
