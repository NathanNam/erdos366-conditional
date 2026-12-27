import Jet93
import OAI.NumberTheory.Beal.Jets.Algebra
import OAI.NumberTheory.Beal.Jets.FontaineWitt
import OAI.NumberTheory.Beal.Jets.FontaineDual

/-! A concrete model of the Jet93 rules. The codomain of the Beal jet is the
completion, so all field operations in Jet93 are interpreted on ℂ_[p]. The
normalized Beal jet is its restriction to algebraic arguments. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Nat.Primes} (F : Fontaine p) {x y : ℂ_[p]} {a b : ℝ}

def depth (p : Nat.Primes) : Jet93.Depth ℂ_[p] where
  atLeast := VBound p.val
  weak := fun hx h => hx.mono h
  add := fun hx hy => hx.add hy
  sub := fun hx hy => hx.sub hy
  mul := fun hx hy => hx.mul hy

theorem exactDepth (h : VExact p.val x a) : (depth p).Exact x a := by
  refine ⟨h.bound,?_⟩
  intro y b hxy
  change VBound p.val (x*y) b at hxy
  simpa only [mul_div_cancel_left₀ _ h.ne] using! hxy.div h

def logD (x : ℂ_[p]) := F.D x / x

@[simp] theorem mul_logD (x : ℂ_[p]) : x * logD F x = F.D x := by
  by_cases hx : x = 0
  · simp [hx]
  exact mul_div_cancel₀ _ hx

theorem logRule : Jet93.LogRule (depth p) (logD F) := by
  intro x y hx hy
  change VBound p.val _ _
  rw [VBound,neg_zero,Real.rpow_zero]
  have h := F.D_mul x y
  rw [← norm_mul] at h
  have i := (div_le_one (norm_pos_iff.mpr (mul_ne_zero hx hy))).2 h
  rw [← norm_div] at i
  convert i using 2
  unfold logD
  field_simp
  ring

theorem add_err (hx : VBound p.val x a) (hy : VBound p.val y a) :
    VBound p.val (F.D (x+y)-F.D x-F.D y) a :=
  (F.D_add x y).trans (max_le hx hy)

/-- Stronger form of the four-term rule, at a common arbitrary depth.
This includes zero arguments. -/
theorem four_at {z w : ℂ_[p]} (he : x-y+z-w=0)
    (hx : VBound p.val x a) (hy : VBound p.val y a)
    (hz : VBound p.val z a) (hw : VBound p.val w a) :
    VBound p.val (F.D x-F.D y+F.D z-F.D w) a := by
  have h := add_err F hx hz
  rw [show x+z=y+w by linear_combination he] at h
  apply ((add_err F hy hw).sub h).congr
  ring

theorem fourRule : Jet93.FourRule (depth p) (logD F) := by
  intro x y z w he hx hy hz hw
  simp only [mul_logD]
  exact four_at F he hx hy hz hw

/-- Restriction to algebraic arguments, following QuarticCeiling.witness. -/
def normalized : Jet p.val where
  D x := F.D x
  add x y := by
    rw [show ((x+y:PadicAlgCl p):ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! F.D_add x y
  mul x y := by
    rw [show ((x*y:PadicAlgCl p):ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! F.D_mul x y

theorem Dp : F.D (p.val:ℂ_[p]) = 1 := by
  have hi := F.snd_dual_param
  rw [Fontaine.param,map_sub,map_natCast,TrivSqZeroExt.snd_sub] at hi
  have hu : ‖(p.val:ℂ_[p.val])‖ ≤ 1 := by
    have k := VBound.natCast (p:=p.val) (K:=ℂ_[p.val]) p.val
    simpa [VBound] using k
  rw [F.D_of hu] at hi
  have h (n : ℕ) : TrivSqZeroExt.snd (n:DualNumber ℂ_[p.val]) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, TrivSqZeroExt.snd_add, ih]; simp
  rw [h] at hi
  simpa using hi

@[simp] theorem normalized_D (u : PadicAlgCl p.val) :
    (normalized F).D u = F.D (u : ℂ_[p]) := rfl

theorem normalized_p : (normalized F).D p.val = 1 := by
  rw [normalized_D,PadicComplex.coe_eq,map_natCast,Dp]

theorem model (p : Nat.Primes) : ∃ F : Fontaine p,
    (normalized F).D p.val = 1 ∧ Jet93.LogRule (depth p) (logD F) ∧
      Jet93.FourRule (depth p) (logD F) := by
  obtain ⟨F⟩ := nonempty_fontaine p
  exact ⟨F,normalized_p F,logRule F,fourRule F⟩

end
end Fontaine93

#print axioms Fontaine93.exactDepth
#print axioms Fontaine93.four_at
#print axioms Fontaine93.Dp
#print axioms Fontaine93.model
