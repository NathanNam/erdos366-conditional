import RealList

/-! Extend actual rational list costs to real shifts. The input is twice
the nonnegative shift in units where v(p)=1. Reflection to negative
arguments is only a device for using density on the whole real line. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

def extendQ (g : ℚ → ℝ) : ℝ → ℝ := Rat.isDenseEmbedding_coe_real.isDenseInducing.extend g

theorem extendQ_eq {g : ℚ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ r : ℚ, f r = g r) : extendQ g = f :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_unique h hf

theorem extendQ_lip {g : ℚ → ℝ} {l : NNReal} (h : LipschitzWith l g) :
    LipschitzWith l (extendQ g) := by
  have hc : Continuous (extendQ g) := (uniformContinuous_uniformly_extend
    Rat.isUniformEmbedding_coe_real.isUniformInducing Rat.denseRange_cast
    h.uniformContinuous).continuous
  have he (a : ℚ) : extendQ g a = g a :=
    Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_eq h.continuous a
  apply LipschitzWith.of_dist_le_mul
  refine (Rat.denseRange_cast (𝕜:=ℝ)).induction_on₂
    (p:=fun x y => dist (extendQ g x) (extendQ g y) ≤ (l:ℝ) * dist x y) ?_ ?_
  · exact isClosed_le ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  · intro a b
    rw [he,he,Rat.dist_cast]
    exact h.dist_le_mul a b

def bracket (F : Fontaine p) (r : ℚ) : F.A := (shift_exists F |r| (abs_nonneg _)).choose

theorem valid (F : Fontaine p) (r : ℚ) : RationalShift F |r| (bracket F r) :=
  (shift_exists F |r| (abs_nonneg _)).choose_spec

variable (X : Model F s Q d)
def rationalA (L : Schedule n) (r : ℚ) := (modelRows X (valid F r) n).cost 0 L

def listA (L : Schedule n) : ℝ → ℝ := extendQ (rationalA X L)

def slope (L : Schedule n) : NNReal := ⟨(L.length:ℝ)*n/2,by positivity⟩

theorem rational_lip (L : Schedule n) : LipschitzWith (slope L) (rationalA X L) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Rat.dist_eq]
  have h := cost_bound X (valid F a) (valid F b) L
  rw [Rat.cast_abs,Rat.cast_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (slope L).property)

theorem listA_lip (L : Schedule n) : LipschitzWith (slope L) (listA X L) :=
  extendQ_lip (rational_lip X L)

theorem listA_cast (L : Schedule n) (r : ℚ) :
    listA X L r = (modelRows X (valid F r) n).cost 0 L :=
  Rat.isDenseEmbedding_coe_real.isDenseInducing.extend_eq (rational_lip X L).continuous r

theorem listA_spec (L : Schedule n) (hq : 0 ≤ q) (hU : RationalShift F q U) :
    listA X L q = (modelRows X hU n).cost 0 L := by
  rw [listA_cast]
  have h := cost_bound X (valid F q) hU L
  simpa [abs_of_nonneg hq,sub_eq_zero] using h

end
end Global366.RealLocal

#print axioms Global366.RealLocal.listA_lip
#print axioms Global366.RealLocal.listA_spec
