import PivotJoint
import PivotUnique

/-! Algebraic coefficient data for the eight-slot finite schedule.
A generator is lifted once for all four polynomials in a slot at each
precision. Representatives may have different powers of p as denominators
at different precisions, so we compare their cross products. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Polynomial Lift93 SlotLift PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {p : Nat.Primes} (F : Fontaine p)

structure SourceAt (j d : ℕ) (s : ℂ_[p]) (Q : Quad ℚ[X]) (x : B F)
    (V : F.A) (T : Quad F.A) : Prop where
  preserves : Preserves F j s d x
  cleared : Matches F x Q V T
  power : ∃ k : ℕ, V = (p.val : F.A)^k
  nonzero : F.atShift j V ≠ 0
  residue : F.atShift j T.det = (F.atShift j V)^2
  precise : incl F (F.ξ j)^d ∣ incl F (T.det - V^2)

theorem source_at (j d : ℕ) {s : ℂ_[p]} (hs : IsAlgebraic ℚ s) (Q : Quad ℚ[X])
    (hd : aeval s Q.det = 1) : ∃ x V T, SourceAt F j d s Q x V T := by
  obtain ⟨x,hx⟩ := relations F j hs d
  obtain ⟨V,T,hv,hp,hm⟩ := common_denominator F j hx.1 Q
  exact ⟨x,V,T,hx,hm,hp,hv,residue_det F j hx.1 hm hd,precise_det F j hx hm hd⟩

def Cross (j d : ℕ) (V W : F.A) (T H : Quad F.A) : Prop :=
  incl F (F.ξ j)^d ∣ incl F (T.a*W-H.a*V) ∧
  incl F (F.ξ j)^d ∣ incl F (T.b*W-H.b*V) ∧
  incl F (F.ξ j)^d ∣ incl F (T.c*W-H.c*V) ∧
  incl F (F.ξ j)^d ∣ incl F (T.d*W-H.d*V)

theorem source_coherent {j d e : ℕ} {s : ℂ_[p]} (hs : IsAlgebraic ℚ s)
    {Q : Quad ℚ[X]} {x y : B F} {V W : F.A} {T H : Quad F.A}
    (hx : SourceAt F j d s Q x V T) (hy : SourceAt F j e s Q y W H) (hle : d ≤ e) :
    incl F (F.ξ j)^d ∣ x-y ∧ Cross F j d V W T H := by
  have hr := minpoly.aeval ℚ s
  have hxy : incl F (F.ξ j)^d ∣ x-y := hensel_unique F j (minpoly.irreducible hs.isIntegral).separable hr d
    hx.preserves.1 hy.preserves.1 (hx.preserves.2 _ hr)
    ((pow_dvd_pow _ hle).trans (hy.preserves.2 _ hr))
  have hentry (f : ℚ[X]) (a b : F.A)
      (ha : incl F a = aeval x f * incl F V) (hb : incl F b = aeval y f * incl F W) :
      incl F (F.ξ j)^d ∣ incl F (a*W-b*V) := by
    have hf := sub_dvd_eval_sub x y (f.map (algebraMap ℚ (B F)))
    rw [eval_map_algebraMap,eval_map_algebraMap] at hf
    rw [map_sub,map_mul,map_mul,ha,hb,mul_right_comm (aeval y f),← sub_mul,← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hxy.trans hf) _) _
  obtain ⟨xa,xb,xc,xd⟩ := hx.cleared
  obtain ⟨ya,yb,yc,yd⟩ := hy.cleared
  exact ⟨hxy,hentry _ _ _ xa ya,hentry _ _ _ xb yb,hentry _ _ _ xc yc,hentry _ _ _ xd yd⟩

/-- The ordered finite schedule uses the actual two lists of visits
at cutoff 192. This equality does not take a limit in the precision. -/
def OrderedCost (n : ℕ) (u : ℝ) (V : Fin 8 → F.A) (T : Fin 8 → Quad F.A) (U : F.A) : Prop :=
  powerCost (points F 8) (fontaineData p 8) (denominators F V U) n
      (SymStep.shifted F T U) (L192 p u) (M192 p u n) =
    Orders.J n * (twoCost (points F 8) (fontaineData p 8) (denominators F V U)
      (SymStep.shifted F T U) (L192 p u) -
        (fontaineData p 8).C (fun i => (levels p u i:ℝ))/2) +
        (n+1:ℝ)*(fontaineData p 8).C (fun i => (n:ℝ)*traceLevels p u i)

theorem source_schedule (q : ℚ) (hq : 0 ≤ q) (s : Fin 8 → ℂ_[p])
    (hs : ∀ i, IsAlgebraic ℚ (s i)) (Q : Fin 8 → Quad ℚ[X])
    (hd : ∀ i, aeval (s i) (Q i).det = 1) :
    ∃ (U : F.A) (x : ℕ → Fin 8 → B F) (V : ℕ → Fin 8 → F.A)
        (T : ℕ → Fin 8 → Quad F.A),
      RationalShift F q U ∧
      (∀ d i, SourceAt F i.val d (s i) (Q i) (x d i) (V d i) (T d i)) ∧
      (∀ d e, d ≤ e → ∀ i : Fin 8, incl F (F.ξ i.val)^d ∣ x d i - x e i ∧
        Cross F i.val d (V d i) (V e i) (T d i) (T e i)) ∧
      ∀ d n : ℕ, Even n → ∀ u : ℝ, 1 ≤ u → OrderedCost F n u (V d) (T d) U := by
  obtain ⟨U,hU⟩ := shift_exists F q hq
  choose x V T h using fun (d : ℕ) (i : Fin 8) => source_at F i.val d (hs i) (Q i) (hd i)
  refine ⟨U,x,V,T,hU,h,fun d e hle i => source_coherent F (hs i) (h d i) (h e i) hle,?_⟩
  intro d n he u hu
  exact finite_W10 F n he u hu (T d) (V d) U (fun i => (h d i).nonzero)
    (fun i => (hU.2 i.val).ne) (fun i => (h d i).residue)

end
end Global366.SymStep
#print axioms Global366.SymStep.source_at
#print axioms Global366.SymStep.source_coherent
#print axioms Global366.SymStep.source_schedule
