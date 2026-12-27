import PivotHensel
import PivotLift

/-! A single lift of an algebraic generator supplies the entire coefficient
matrix at a slot. Relations over the rationals hold to any requested
precision before clearing a common power of p. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets TrivSqZeroExt
open Polynomial Lift93 SlotLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)

def Preserves (s : ℂ_[p]) (d : ℕ) (x : B F) : Prop :=
  loc F j x = inl s ∧
    ∀ Q : ℚ[X], aeval s Q = 0 → incl F (F.ξ j)^d ∣ aeval x Q

theorem relations {s : ℂ_[p]} (hs : IsAlgebraic ℚ s) (d : ℕ) :
    ∃ x : B F, Preserves F j s d x := by
  obtain ⟨x,hx,h⟩ := hensel F j (minpoly.irreducible hs.isIntegral).separable
    (minpoly.aeval ℚ s) d
  refine ⟨x,hx,fun Q hQ => h.trans ?_⟩
  exact map_dvd (aeval x) (minpoly.dvd ℚ s hQ)

theorem loc_polynomial {s : ℂ_[p]} {x : B F} (h : loc F j x = inl s) (Q : ℚ[X]) :
    loc F j (aeval x Q) = inl (aeval s Q) := by
  rw [← RingHom.toRatAlgHom_apply (loc F j),← aeval_algHom_apply,
    RingHom.toRatAlgHom_apply,h]
  exact aeval_algHom_apply (inlAlgHom ℚ ℂ_[p] ℂ_[p]) s Q

def Matches (x : B F) (Q : Quad ℚ[X]) (V : F.A) (T : Quad F.A) : Prop :=
  incl F T.a = aeval x Q.a * incl F V ∧
  incl F T.b = aeval x Q.b * incl F V ∧
  incl F T.c = aeval x Q.c * incl F V ∧
  incl F T.d = aeval x Q.d * incl F V

theorem common_denominator {s : ℂ_[p]} {x : B F} (h : loc F j x = inl s) (Q : Quad ℚ[X]) :
    ∃ V T, F.atShift j V ≠ 0 ∧ (∃ k : ℕ, V = (p.val:F.A)^k) ∧ Matches F x Q V T := by
  obtain ⟨w,a,ha,ea,l,rfl⟩ := clear_row F j (loc_polynomial F j h Q.a)
  obtain ⟨w,b,hb,eb,m,rfl⟩ := clear_row F j (loc_polynomial F j h Q.b)
  obtain ⟨w,c,hc,ec,n,rfl⟩ := clear_row F j (loc_polynomial F j h Q.c)
  obtain ⟨w,e,he,ee,r,rfl⟩ := clear_row F j (loc_polynomial F j h Q.d)
  let z := (p.val:F.A)
  refine ⟨z^(l+m+n+r),⟨a*z^m*z^n*z^r,b*z^l*z^n*z^r,c*z^l*z^m*z^r,e*z^l*z^m*z^n⟩,
    ?_,⟨_,rfl⟩,?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ (by unfold z; rw [map_natCast]; exact_mod_cast p.prop.ne_zero)
  · simp only [Matches,z,pow_add,map_mul,ea,eb,ec,ee]
    exact ⟨by ring,by ring,by ring,by ring⟩

theorem residue_entry {s : ℂ_[p]} {x : B F} (h : loc F j x = inl s)
    {Q : ℚ[X]} {V a : F.A} (he : incl F a = aeval x Q * incl F V) :
    F.atShift j a = aeval s Q * F.atShift j V := by
  rw [← Lift93.first,← loc_incl,he,map_mul,loc_polynomial F j h,loc_incl,
    fst_mul,fst_inl,Lift93.first]

theorem residue_det {s : ℂ_[p]} {x : B F} (h : loc F j x = inl s)
    {Q : Quad ℚ[X]} {V : F.A} {T : Quad F.A} (hm : Matches F x Q V T)
    (hd : aeval s Q.det = 1) : F.atShift j T.det = (F.atShift j V)^2 := by
  obtain ⟨a,b,c,e⟩ := hm
  rw [Quad.det,map_sub,map_mul,map_mul,residue_entry F j h a,residue_entry F j h b,
    residue_entry F j h c,residue_entry F j h e]
  rw [Quad.det,map_sub,map_mul,map_mul] at hd
  linear_combination (F.atShift j V)^2 * hd

theorem precise_det {s : ℂ_[p]} {x : B F} {d : ℕ} (h : Preserves F j s d x)
    {Q : Quad ℚ[X]} {V : F.A} {T : Quad F.A} (hm : Matches F x Q V T)
    (hd : aeval s Q.det = 1) :
    incl F (F.ξ j)^d ∣ incl F (T.det - V^2) := by
  have he := h.2 (Q.det-1) (by rw [map_sub,map_one,hd,sub_self])
  obtain ⟨a,b,c,e⟩ := hm
  convert dvd_mul_of_dvd_left he ((incl F V)^2) using 1
  simp only [Quad.det,map_sub,map_mul,map_pow,map_one,a,b,c,e]
  ring

end
end Global366.SymStep
#print axioms Global366.SymStep.relations
#print axioms Global366.SymStep.common_denominator
#print axioms Global366.SymStep.residue_det
#print axioms Global366.SymStep.precise_det
