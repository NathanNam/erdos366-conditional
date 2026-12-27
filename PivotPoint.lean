import Fontaine93
import BriefOrdersPivot

/-! A slot in either arithmetic ring. Inputs range over the integral
ring even when row valuations will later be shifted by a denominator. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
variable {p : Nat.Primes} {A : Type} [CommRing A]

structure Point (p : Nat.Primes) (A : Type) [CommRing A] where
  θ : A →+* ℂ_[p]
  ξ : A
  reg : IsLeftRegular ξ
  ker (x : A) : θ x = 0 ↔ ξ ∣ x
  small (x : A) : ‖θ x‖ ≤ 1
  lift (x : ℂ_[p]) : ‖x‖ ≤ 1 → ∃ a : A, θ a = x

namespace Point

def base (F : Fontaine p) (j : ℕ) : Point p F.A where
  θ := F.atShift j
  ξ := F.ξ j
  reg := (isRegular_iff_ne_zero.mpr (F.ξ_ne j)).left
  ker x := ⟨fun h => F.dvd_of_atShift h,by
    rintro ⟨u,rfl⟩
    rw [map_mul,F.atShift_ξ,zero_mul]⟩
  small := F.norm_atShift_le j
  lift x h := ⟨F.br j x,F.br_spec j h⟩

def branch {E : Type} [Field E] [NumberField E] (P : Prism p E) (s : Slot p E) :
    Point p P.R where
  θ := P.ev s
  ξ := P.eta s
  reg := (isRegular_iff_mem_nonZeroDivisors.mpr (P.eta_regular s)).left
  ker := P.ker s
  small := P.norm_ev_le_one s
  lift x h := ⟨P.teich s.1 x,P.ev_teich s.1 s.2 x h⟩

variable (P : Point p A)
@[simp] theorem dies : P.θ P.ξ = 0 := (P.ker _).mpr dvd_rfl

theorem small_bound (x : A) : VBound p.val (P.θ x) 0 := by
  simpa [VBound] using P.small x

/-- A denominator nonzero at the slot can be cleared to every order. -/
theorem cancel {d : A} (hd : P.θ d ≠ 0) (k : ℕ) (x : A) :
    P.ξ^k ∣ d*x ↔ P.ξ^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    refine ⟨fun h => ?_,fun h => dvd_mul_of_dvd_right h _⟩
    have hh := (pow_dvd_pow P.ξ (show 1 ≤ k+1 by omega)).trans h
    rw [pow_one,← P.ker,map_mul] at hh
    obtain ⟨z,rfl⟩ := (P.ker x).mp ((mul_eq_zero.mp hh).resolve_left hd)
    rwa [pow_succ',mul_left_comm,P.reg.dvd_cancel_left,ih,← P.reg.dvd_cancel_left,
      ← pow_succ'] at h

theorem next_iff (k : ℕ) {x y : A} (h : x = P.ξ^k*y) :
    P.ξ^(k+1) ∣ x ↔ P.θ y = 0 := by
  rw [h,pow_succ,(P.reg.pow k).dvd_cancel_left,P.ker]

theorem quotient_unique (k : ℕ) {x y z : A} (h : x = P.ξ^k*y) (g : x = P.ξ^k*z) : y = z :=
  (P.reg.pow k) (h.symm.trans g)

end Point
end
end Global366.SymStep
#print axioms Global366.SymStep.Point.base
#print axioms Global366.SymStep.Point.branch
#print axioms Global366.SymStep.Point.cancel
