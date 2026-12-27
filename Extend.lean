import Dense
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Extend the infimum of every nonempty, bounded-below set of prices
    from realizable shifts. The zero-distance bound gives independence
    from the choice of Teichmüller representative. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {p : Nat.Primes} (F : Fontaine p)

def PivotBounds (J : F.A → ℝ → Prop) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (x/2) →
    {z | J U z}.Nonempty ∧ BddBelow {z | J U z}

def PivotLip (J : F.A → ℝ → Prop) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → ∀ U ∈ F.T, ∀ V ∈ F.T,
    VExact p.val (F.atShift 0 U) (x/2) → VExact p.val (F.atShift 0 V) (y/2) →
    |sInf {z | J U z} - sInf {z | J V z}| ≤ 4 * |x-y|

variable {J : F.A → ℝ → Prop} {w a b : ℝ}

/-- A single extension in the shift variable serves all weights and all
    positive reciprocal-frequency bands. -/
theorem extend_prices (hb : PivotBounds F J) (hlip : PivotLip F J) :
    ∃ H : ℝ → ℝ, LipschitzWith 4 H ∧
      ∀ x : ℝ, 0 ≤ x → ∀ U ∈ F.T, VExact p.val (F.atShift 0 U) (x/2) →
        IsGLB {z | J U z} (H x) := by
  classical
  let S := {x : ℝ | 0 ≤ x ∧ LiftShift93.Realizable F 0 x}
  let f : ℝ → ℝ := fun x => if h : LiftShift93.Realizable F 0 x then
    sInf {z | J (Classical.choose h) z} else 0
  have eq (x : ℝ) (hx : 0 ≤ x) (U : F.A) (ht : U ∈ F.T)
      (hu : VExact p.val (F.atShift 0 U) (x/2)) : f x = sInf {z | J U z} := by
    have h : LiftShift93.Realizable F 0 x := ⟨U,ht,hu⟩
    have hv := Classical.choose_spec h
    have hd := hlip x hx x hx _ hv.1 U ht hv.2 hu
    rw [sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hd
    simpa only [f,dite_eq_left h] using hd
  have li : LipschitzOnWith 4 f S := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro x ⟨hx,U,ht,hu⟩ y ⟨hy,V,hs,hv⟩
    rw [Real.dist_eq,Real.dist_eq,eq x hx U ht hu,eq y hy V hs hv]
    simpa using hlip x hx y hy U ht V hs hu hv
  obtain ⟨H,hH,hf⟩ := li.extend_real
  refine ⟨H,hH,fun x hx U ht hu => ?_⟩
  obtain ⟨hne,hbnd⟩ := hb x hx U ht hu
  have hS : x ∈ S := ⟨hx,U,ht,hu⟩
  rw [← hf hS,eq x hx U ht hu]
  exact isGLB_csInf hne hbnd

theorem extend_pivots (ha : 0 < a) (_hab : a < b) (hw : 0 ≤ w)
    (hb : PivotBounds F J) (hlip : PivotLip F J) :
    ∃ L, RealPivots F J w a b L := by
  obtain ⟨H,hH,glb⟩ := extend_prices F hb hlip
  have hr : ContinuousOn (fun r => w/r) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
  exact ⟨fun r => H (w/r),hH.continuous.comp_continuousOn hr,
    fun r h => glb _ (div_nonneg hw (ha.le.trans h.1))⟩

end
end Global366
#print axioms Global366.extend_prices
#print axioms Global366.extend_pivots
