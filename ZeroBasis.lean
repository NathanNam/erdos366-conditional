import Bridge366

/-! At zero weight a change of primitive integral basis multiplies
both readings, in every slot, by a single unit. In particular, it
preserves the exact values used by the successive minimum tests. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} (F : Fontaine p)

def BasisMap (s t : ℂ_[p]) (M : Col F → Col F) (q : ℂ_[p]) : Prop :=
  VExact p.val q 0 ∧ ∀ (j : ℕ) (X : Col F),
    first F j 1 t (M X) = q * first F j 1 s X ∧
    second F j 1 t (M X) = q * second F j 1 s X

/-- Act on columns by the integral matrix u.f * t.f⁻¹. -/
theorem changeBasis {x y : ℂ_[p]} {t u : Test p} (ht : Fits t x y) (hu : Fits u x y) :
    ∃ M q, BasisMap F t.s u.s M q := by
  obtain ⟨A,hA⟩ := ht.1
  obtain ⟨B,hB⟩ := hu.1
  let q := A/B
  have hq : VExact p.val q 0 := by
    rw [VExact,neg_zero,Real.rpow_zero,show q = A/B from rfl,norm_div]
    rw [← chart_content hA,chart_content hB]
    exact div_self (norm_ne_zero_iff.mpr hB.1)
  have e1 : (u.f.i:ℂ_[p])+u.s*u.f.k = q*((t.f.i:ℂ_[p])+t.s*t.f.k) := by
    apply mul_left_cancel₀ hB.1
    rw [← mul_assoc,show B*q=A from mul_div_cancel₀ _ hB.1,hB.2.2.1,hA.2.2.1]
  have e2 : (u.f.j:ℂ_[p])+u.s*u.f.l = q*((t.f.j:ℂ_[p])+t.s*t.f.l) := by
    apply mul_left_cancel₀ hB.1
    rw [← mul_assoc,show B*q=A from mul_div_cancel₀ _ hB.1,hB.2.2.2,hA.2.2.2]
  let i := u.f.i*t.f.l-u.f.j*t.f.k
  let j := u.f.j*t.f.i-u.f.i*t.f.j
  let k := u.f.k*t.f.l-u.f.l*t.f.k
  let l := u.f.l*t.f.i-u.f.k*t.f.j
  have d1 : (i:ℂ_[p])+u.s*k = q := by
    unfold i k
    push_cast
    linear_combination (t.f.l:ℂ_[p])*e1 - (t.f.k:ℂ_[p])*e2 + q*t.f.det_cast (K:=ℂ_[p])
  have d2 : (j:ℂ_[p])+u.s*l = q*t.s := by
    unfold j l
    push_cast
    linear_combination (t.f.i:ℂ_[p])*e2 - (t.f.j:ℂ_[p])*e1 + q*t.s*t.f.det_cast (K:=ℂ_[p])
  let M : Col F → Col F := fun X => (i*X.1+j*X.2,k*X.1+l*X.2)
  refine ⟨M,q,hq,?_⟩
  intro n X
  have he : value F n 1 u.s (M X) = inl q * value F n 1 t.s X := by
    let φ : ℂ_[p] →+* DualNumber ℂ_[p] := inlHom ℂ_[p] ℂ_[p]
    have h1 := congrArg φ d1
    have h2 := congrArg φ d2
    simp only [map_add,map_mul,map_intCast] at h1 h2
    let Z := F.dual (F.frob n X.1)
    let W := F.dual (F.frob n X.2)
    simp only [value,M,one_mul,map_add,map_mul,map_intCast]
    change (i*Z+j*W)+φ u.s*(k*Z+l*W) = φ q*(Z+φ t.s*W)
    linear_combination Z*h1 + W*h2
  simp only [first,second,he,fst_mul,fst_inl,DualNumber.snd_mul,snd_inl,zero_mul,
    add_zero,mul_neg,and_self]

namespace BasisMap
variable {F} {s t q : ℂ_[p]} {M : Col F → Col F} (hm : BasisMap F s t M q)
variable {H H' : Col F → Prop} {a : ℝ} {X : Col F}
include hm

theorem vanish (j : ℕ) (h : first F j 1 s X = 0) : first F j 1 t (M X) = 0 := by
  rw [(hm.2 j X).1,h,mul_zero]

theorem kernel (j : ℕ) (h : K F j s X) : K F j t (M X) :=
  ⟨hm.vanish j h.1,by rw [(hm.2 j X).2,h.2,mul_zero]⟩

theorem single (j : ℕ) (hk : ∀ X, H X → H' (M X))
    (ha : Single F j s H a) : Single F j t H' a := by
  obtain ⟨Y,hY,hy⟩ := ha
  refine ⟨M Y,hk Y hY,?_⟩
  rw [(hm.2 j Y).1]
  simpa only [zero_add] using hm.1.mul hy

theorem double (j : ℕ) (hk : ∀ X, H X → H' (M X))
    (ha : Double F j s H a) : Double F j t H' a := by
  obtain ⟨Y,Z,hY,hZ,hz,hyz⟩ := ha
  refine ⟨M Y,M Z,hk Y hY,hk Z hZ,hm.vanish j hz,?_⟩
  rw [(hm.2 j Y).1,(hm.2 j Z).2,mul_mul_mul_comm]
  simpa only [zero_add] using (hm.1.mul hm.1).mul hyz

end BasisMap
end
end Global366
#print axioms Global366.changeBasis
#print axioms Global366.BasisMap.single
#print axioms Global366.BasisMap.double
