import Bridge366
import LineGeometry

/-! For two completions of the same rational line the transition matrix
is lower triangular. Multiplying its lower-left entry by U² transports
every cleared row at once, without needing to divide by U. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p : Nat.Primes} (F : Fontaine p)

structure LineMap (s t : ℂ_[p]) where
  M : F.A → Col F → Col F
  q : ℂ_[p]
  unit : VExact p.val q 0
  scale : ∀ U j X,
    value F j (U^2) t (M U X) = inl q * value F j (U^2) s X

variable {x y : ℂ_[p]} {t u : Test p}

theorem line_map (ht : Fits t x y) (hu : Fits u x y) (hs : sameLine t.f u.f) :
    Nonempty (LineMap F t.s u.s) := by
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
  let k := u.f.k*t.f.l-u.f.l*t.f.k
  let l := u.f.l*t.f.i-u.f.k*t.f.j
  have d1 : (i:ℂ_[p])+u.s*k = q := by
    unfold i k
    push_cast
    linear_combination (t.f.l:ℂ_[p])*e1 - (t.f.k:ℂ_[p])*e2 + q*t.f.det_cast (K:=ℂ_[p])
  have d2 : u.s*l = q*t.s := by
    have zero : (t.f.i:ℂ_[p])*u.f.j = t.f.j*u.f.i := by exact_mod_cast (show
      t.f.i*u.f.j = t.f.j*u.f.i from hs)
    unfold l
    push_cast
    linear_combination (t.f.i:ℂ_[p])*e2 - (t.f.j:ℂ_[p])*e1 + q*t.s*t.f.det_cast (K:=ℂ_[p]) - zero
  let M : F.A → Col F → Col F := fun U X => (i*X.1,k*(U^2*X.1)+l*X.2)
  refine ⟨⟨M,q,hq,?_⟩⟩
  intro U n X
  let φ : ℂ_[p] →+* DualNumber ℂ_[p] := inlHom ℂ_[p] ℂ_[p]
  have h1 := congrArg φ d1
  have h2 := congrArg φ d2
  simp only [map_add,map_mul,map_intCast] at h1 h2
  let Z := F.dual (F.frob n (U^2*X.1))
  let W := F.dual (F.frob n X.2)
  have e : i*Z+φ u.s*(k*Z+l*W) = φ q*(Z+φ t.s*W) := by
    linear_combination Z*h1 + W*h2
  simpa only [value,M,Z,W,map_mul,map_add,map_intCast,mul_left_comm (U^2) (i:F.A)] using! e

namespace LineMap
variable {F} {s r : ℂ_[p]} (L : LineMap F s r)
variable {U : F.A} {j : ℕ} {X : Col F} {z : DualNumber ℂ_[p]}
variable {H H' : Col F → Prop} {a : ℝ}
include L

theorem rep (h : Represents F j U s X z) :
    Represents F j U r (L.M U X) (inl L.q * z) := by
  unfold Represents at *
  rw [L.scale,← h,mul_left_comm]

theorem k1 (h : K1 F s U j X) : K1 F r U j (L.M U X) := by
  unfold K1 first at *
  rw [L.scale,fst_mul,h,mul_zero]

theorem k2 (h : K2 F s U j X) : K2 F r U j (L.M U X) := by
  refine ⟨L.k1 h.1,?_⟩
  have hh := neg_eq_zero.mp h.2
  simp only [second,L.scale,DualNumber.snd_mul,snd_inl,hh,mul_zero,zero_mul,add_zero,neg_zero]

theorem single (hk : ∀ X, H X → H' (L.M U X)) (ha : JSingle F s U j H a) :
    JSingle F r U j H' a := by
  obtain ⟨X,z,hX,hz,h⟩ := ha
  refine ⟨_,_,hk X hX,L.rep hz,?_⟩
  rw [fst_mul,fst_inl]
  simpa only [zero_add] using L.unit.mul h

theorem double (hk : ∀ X, H X → H' (L.M U X)) (ha : JDouble F s U j H a) :
    JDouble F r U j H' a := by
  obtain ⟨X,Y,z,y,hX,hY,hz,hy,h0,h⟩ := ha
  refine ⟨_,_,_,_,hk X hX,hk Y hY,L.rep hz,L.rep hy,?_,?_⟩
  · rw [fst_mul,h0,mul_zero]
  · rw [fst_mul,fst_inl,DualNumber.snd_mul,snd_inl,fst_inl,zero_mul,add_zero,
      ← mul_neg,mul_mul_mul_comm]
    simpa only [zero_add] using (L.unit.mul L.unit).mul h

theorem words :
    J1 F s ≤ J1 F r ∧ J2 F s ≤ J2 F r ∧ J21 F s ≤ J21 F r ∧
    J22 F s ≤ J22 F r ∧ J12 F s ≤ J12 F r ∧ J121 F s ≤ J121 F r := by
  have h1 : J1 F s ≤ J1 F r := fun _ _ h => L.single (fun _ _ => trivial) h
  have h2 : J2 F s ≤ J2 F r := fun _ _ h => L.double (fun _ _ => trivial) h
  refine ⟨h1,h2,?_,?_,?_,?_⟩
  · rintro U a ⟨b,c,hb,hc,rfl⟩
    exact ⟨_,_,h2 U b hb,L.single (fun _ h => L.k2 h) hc,rfl⟩
  · rintro U a ⟨b,c,hb,hc,rfl⟩
    exact ⟨_,_,h2 U b hb,L.double (fun _ h => L.k2 h) hc,rfl⟩
  · rintro U a ⟨b,c,hb,hc,rfl⟩
    exact ⟨_,_,h1 U b hb,L.double (fun _ h => L.k1 h) hc,rfl⟩
  · rintro U a ⟨b,c,d,hb,hc,hd,rfl⟩
    exact ⟨_,_,_,h1 U b hb,L.double (fun _ h => L.k1 h) hc,
      L.single (fun _ h => ⟨L.k1 h.1,L.k2 h.2⟩) hd,rfl⟩

end LineMap

theorem sameWords (ht : Fits t x y) (hu : Fits u x y) (hs : sameLine t.f u.f) :
    J1 F t.s = J1 F u.s ∧ J2 F t.s = J2 F u.s ∧ J21 F t.s = J21 F u.s ∧
    J22 F t.s = J22 F u.s ∧ J12 F t.s = J12 F u.s ∧ J121 F t.s = J121 F u.s := by
  have hs' : sameLine u.f t.f := by
    unfold sameLine at *
    rw [mul_comm u.f.i,mul_comm u.f.j,hs]
  obtain ⟨a,b,c,d,e,f⟩ := (line_map F ht hu hs).some.words
  obtain ⟨a',b',c',d',e',f'⟩ := (line_map F hu ht hs').some.words
  exact ⟨le_antisymm a a',le_antisymm b b',le_antisymm c c',
    le_antisymm d d',le_antisymm e e',le_antisymm f f'⟩

theorem basisSameFn (ht : Fits t x y) (hu : Fits u x y) (hs : sameLine t.f u.f) :
    direct F t.s = direct F u.s := by
  obtain ⟨a,b,c,d,e,f⟩ := sameWords F ht hu hs
  funext w
  unfold direct
  rw [a,b,c,d,e,f]

theorem basisSame (ht : Fits t x y) (hu : Fits u x y) (hs : sameLine t.f u.f)
    (w : ℝ) (_hw : 0 ≤ w) : direct F t.s w = direct F u.s w :=
  congrFun (basisSameFn F ht hu hs) w

end
end Global366
#print axioms Global366.line_map
#print axioms Global366.sameWords
#print axioms Global366.basisSame
