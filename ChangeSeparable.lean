import PivotJoint
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Algebraic rows and localization. Nonzero residue of the derivative
is enough for uniqueness at every order, without assuming that the
base parameter generates a prime ideal in the coefficient extension. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Polynomial Lift93 SlotLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {p : Nat.Primes} {A S R : Type} [CommRing A] [CommRing S] [CommRing R]

private theorem evalZ_map (f : A →+* S) (x : A) (g : ℤ[X]) :
    f (eval₂ (Int.castRingHom A) x g) = eval₂ (Int.castRingHom S) (f x) g := by
  simp only [eval₂_eq_sum,Polynomial.sum,map_sum,map_mul,map_pow,Int.coe_castRingHom,map_intCast]

private theorem separable_factor (θ : S →+* ℂ_[p]) (η : S) (d : ℕ)
    (x y : S) (g : ℤ[X])
    (hx : η^d ∣ eval₂ (Int.castRingHom S) x g)
    (hy : η^d ∣ eval₂ (Int.castRingHom S) y g)
    (he : θ x = θ y)
    (hn : eval₂ (Int.castRingHom ℂ_[p]) (θ y) g.derivative ≠ 0) :
    ∃ c : S, θ c ≠ 0 ∧ η^d ∣ c*(y-x) := by
  obtain ⟨b,hb⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (g.map (Int.castRingHom S)) y (x-y)
  simp only [derivative_map,eval_map,add_sub_cancel] at hb
  refine ⟨b*(x-y) + eval₂ (Int.castRingHom S) y g.derivative,?_,?_⟩
  · rw [map_add,map_mul,map_sub,he,sub_self,mul_zero,zero_add,evalZ_map]
    exact hn
  · rw [← neg_sub x y,mul_neg,dvd_neg,add_mul,mul_assoc,←sq,eq_sub_of_add_eq hb]
    exact dvd_sub hx hy

theorem separable_transfer (P : Point p A) (Q : Point p S) (φ : A →+* S)
    (hθ : ∀ a, Q.θ (φ a) = P.θ a) (d : ℕ) (x : A) (y : S) (g : ℤ[X])
    (hx : P.ξ^d ∣ eval₂ (Int.castRingHom A) x g)
    (hy : Q.ξ^d ∣ eval₂ (Int.castRingHom S) y g)
    (he : P.θ x = Q.θ y)
    (hn : eval₂ (Int.castRingHom ℂ_[p]) (Q.θ y) g.derivative ≠ 0) :
    Q.ξ^d ∣ y - φ x := by
  have hξ := (Q.ker _).mp ((hθ P.ξ).trans P.dies)
  have hh := map_dvd φ hx
  rw [map_pow,evalZ_map] at hh
  obtain ⟨c,hc,hd⟩ := separable_factor Q.θ Q.ξ d (φ x) y g
    ((pow_dvd_pow_of_dvd hξ d).trans hh) hy ((hθ x).trans he) hn
  exact (Q.cancel hc d _).mp hd

/-- Localizing at a denominator with nonzero residue does not
introduce divisibility by any power of the parameter. -/
theorem reflect_away (Q : Point p S) (a : S) (ha : Q.θ a ≠ 0)
    (R : Type) [CommRing R] [Algebra S R] [IsLocalization.Away a R]
    (d : ℕ) (z : S) (h : (algebraMap S R Q.ξ)^d ∣ algebraMap S R z) :
    Q.ξ^d ∣ z := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj a v
  have eq : algebraMap S R (a^n*z) = algebraMap S R (Q.ξ^d*b) := by
    rw [mul_comm,map_mul,hv,mul_assoc,map_pow,hb,map_mul,map_pow]
  obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq a eq
  have hne (k : ℕ) : Q.θ (a^k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ha
  apply (Q.cancel (hne n) d _).mp
  apply (Q.cancel (hne m) d _).mp
  rw [hm]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Clear the two denominators independently. The representatives
x and y in the localization may have different denominators. -/
theorem separable_fractions (Q : Point p S) (a : S) (ha : Q.θ a ≠ 0)
    [Algebra S R] [IsLocalization.Away a R]
    (θ : R →+* ℂ_[p]) (hθ : ∀ z, θ (algebraMap S R z) = Q.θ z)
    (d : ℕ) (x y : R) (g : ℤ[X])
    (hx : (algebraMap S R Q.ξ)^d ∣ eval₂ (Int.castRingHom R) x g)
    (hy : (algebraMap S R Q.ξ)^d ∣ eval₂ (Int.castRingHom R) y g)
    (he : θ x = θ y)
    (hn : eval₂ (Int.castRingHom ℂ_[p]) (θ y) g.derivative ≠ 0)
    (X V Y W : S) (ex : algebraMap S R X = x*algebraMap S R V)
    (ey : algebraMap S R Y = y*algebraMap S R W) :
    Q.ξ^d ∣ Y*V-X*W := by
  obtain ⟨c,hc,hd⟩ := separable_factor θ (algebraMap S R Q.ξ) d x y g hx hy he hn
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj a c
  have hb' : Q.θ b ≠ 0 := by
    rw [← hθ,← hb,map_mul,map_pow,hθ]
    exact mul_ne_zero hc (pow_ne_zero _ ha)
  apply (Q.cancel hb' d _).mp
  apply reflect_away Q a ha R d
  rw [map_mul,map_sub,map_mul,map_mul,ex,ey,← hb]
  convert dvd_mul_of_dvd_left hd ((algebraMap S R a)^n*algebraMap S R V*algebraMap S R W) using 1
  ring

private theorem evalZ_aeval [Algebra ℚ R] (x : R) (g : ℤ[X]) :
    aeval x (g.map (Int.castRingHom ℚ)) = eval₂ (Int.castRingHom R) x g := by
  rw [aeval_def,eval₂_map]
  exact congrArg (fun f => eval₂ f x g) (Subsingleton.elim _ _)

variable (F : Fontaine p) (j : ℕ) {α : ℂ_[p]} {d : ℕ} {x : B F}

theorem preserved_Z (h : Preserves F j α d x) (f : ℚ[X]) (g : ℤ[X])
    (hg : eval₂ (Int.castRingHom ℂ_[p]) (aeval α f) g = 0) :
    incl F (F.ξ j)^d ∣ eval₂ (Int.castRingHom (B F)) (aeval x f) g := by
  have h0 := h.2 ((g.map (Int.castRingHom ℚ)).comp f)
    (by rw [aeval_comp,evalZ_aeval]; exact hg)
  rwa [aeval_comp,evalZ_aeval] at h0

/-- A polynomial in a lifted generator with integral value X satisfies
the same integral relation through the required precision in A. -/
theorem preserved_integral (h : Preserves F j α d x) (f : ℚ[X]) (g : ℤ[X])
    (hg : eval₂ (Int.castRingHom ℂ_[p]) (aeval α f) g = 0)
    {X : F.A} (he : incl F X = aeval x f) :
    F.ξ j ^ d ∣ eval₂ (Int.castRingHom F.A) X g := by
  have hh := preserved_Z F j h f g hg
  rw [← he,← evalZ_map] at hh
  have hp : F.atShift j (p.val : F.A) ≠ 0 := by
    rw [map_natCast]
    exact_mod_cast p.prop.ne_zero
  exact reflect_away (Point.base F j) (p.val:F.A) hp (B F) d _ hh

/-- Clearing an integer denominator b, including b = p^k, replaces g
by the integral polynomial b^(deg g) g(X/b) encoded by scaleRoots. -/
theorem preserved_numerator (h : Preserves F j α d x) (f : ℚ[X]) (g : ℤ[X])
    (hg : eval₂ (Int.castRingHom ℂ_[p]) (aeval α f) g = 0)
    (b : ℤ) {X : F.A} (hx : incl F X = aeval x f * incl F (b:F.A)) :
    F.ξ j ^ d ∣ eval₂ (Int.castRingHom F.A) X (g.scaleRoots b) := by
  apply preserved_integral F j h (C (b:ℚ) * f)
  · rw [map_mul,aeval_C,map_intCast]
    exact scaleRoots_eval₂_eq_zero (Int.castRingHom ℂ_[p]) hg
  · rw [hx,map_mul,aeval_C,map_intCast,map_intCast,mul_comm]

/-- The integral numerator X of the lifted coefficient f(x), with
denominator V, agrees through order d with the branch coefficient y
after multiplication by V. No choice of lift in S has been assumed. -/
theorem preserved_branch (Q : Point p S) (φ : F.A →+* S)
    (hθ : ∀ z, Q.θ (φ z) = F.atShift j z) (h : Preserves F j α d x)
    (f : ℚ[X]) (g : ℤ[X])
    (hg : eval₂ (Int.castRingHom ℂ_[p]) (aeval α f) g = 0)
    {X V : F.A} (hv : F.atShift j V ≠ 0) (hx : incl F X = aeval x f * incl F V)
    {y : S} (hy : Q.ξ^d ∣ eval₂ (Int.castRingHom S) y g)
    (he : aeval α f = Q.θ y)
    (hn : eval₂ (Int.castRingHom ℂ_[p]) (Q.θ y) g.derivative ≠ 0) :
    Q.ξ^d ∣ y * φ V - φ X := by
  let a := φ (p.val:F.A)
  let T := Localization.Away a
  let ι := algebraMap S T
  have ha : Q.θ a ≠ 0 := by
    rw [show a = φ (p.val:F.A) from rfl,hθ,map_natCast]
    exact_mod_cast p.prop.ne_zero
  let θ : T →+* ℂ_[p] := IsLocalization.Away.lift a (isUnit_iff_ne_zero.mpr ha)
  have hι (b : S) : θ (ι b) = Q.θ b := IsLocalization.Away.lift_eq _ _ _
  let ψ : B F →+* T := IsLocalization.Away.lift (g:=ι.comp φ) (p.val:F.A)
    (IsLocalization.Away.algebraMap_isUnit (S:=T) a)
  have hψ (b : F.A) : ψ (incl F b) = ι (φ b) := IsLocalization.Away.lift_eq _ _ _
  have hξ : Q.ξ ∣ φ (F.ξ j) := (Q.ker _).mp ((hθ _).trans (F.atShift_ξ j))
  have h1 := map_dvd ψ (preserved_Z F j h f g hg)
  rw [map_pow,hψ,evalZ_map] at h1
  have h2 := map_dvd ι hy
  rw [map_pow,evalZ_map] at h2
  have h3 := congrArg ψ hx
  rw [map_mul,hψ,hψ] at h3
  have h4 : θ (ψ (aeval x f)) = θ (ι y) := by
    have hm := congrArg θ h3
    rw [hι,hθ,map_mul,hι,hθ,residue_entry F j h.1 hx,he,← hι y] at hm
    exact mul_right_cancel₀ hv hm.symm
  have hh := separable_fractions Q a ha θ hι d (ψ (aeval x f)) (ι y) g
    ((pow_dvd_pow_of_dvd (map_dvd ι hξ) d).trans h1) h2 h4
    (by rw [hι]; exact hn) (φ X) (φ V) y 1 h3 (by rw [map_one,mul_one])
  rwa [mul_one] at hh

end
end Global366.Change
#print axioms Global366.Change.separable_transfer
#print axioms Global366.Change.reflect_away
#print axioms Global366.Change.separable_fractions
#print axioms Global366.Change.preserved_integral
#print axioms Global366.Change.preserved_numerator
#print axioms Global366.Change.preserved_branch
