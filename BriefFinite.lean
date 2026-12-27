import BriefForm
import BriefSum
import BriefIndex
import BriefSlackBudget

/-! Fixed profile in the scalar term of the transfer inequality.
No zero sum, limiting argument, or numerical hypothesis enters the bound. -/
namespace Global366.Fixed
open Read366 Profile366 Fontaine93 Orders
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem energy : W ≤ 0.0039725 := by
  linarith only [identity,arch_limit,GS_bound,prime_bound]

theorem scalar : W < 0.004 := energy.trans_lt (by norm_num)

/-- The order envelope and finite one-sided energy bound. -/
theorem trace192 :
    (∀ u : ℝ, 0 < u → (orderAt (1/u) : ℝ)/2 ≤ Trace.cut 192 u) ∧
    (∀ u : ℝ, 0 ≤ Trace.cut 192 u ∧ Trace.cut 192 u ≤ 2) ∧
    (∀ u : ℝ, Trace.cut 192 u ≠ 0 → 1 ≤ u ∧ u < 192) ∧ W < 0.004 :=
  ⟨fun _ hu => Trace.majorant (by norm_num) hu,Trace.cut_bounds 192,
   fun _ h => Trace.cut_support h,scalar⟩

/-- This is a conditional use at one family. The transfer and the four-error
bound must still be proved for the same presentation. -/
theorem apply_at {E : Type} [Field E] [NumberField E] {x y : E} {T : Family E}
    {n e : ℕ} {disp res gamma met : ℝ}
    (hn : 0 < n) (he : 0 < e)
    (herr : disp + res + gamma + met ≤ 0.027 * (e * J n))
    (htransfer : (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + (n+1:ℝ)*n^2/J n * W +
        (disp + res + gamma + met)/(e*J n)) :
    (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + 0.051 :=
  Budget.apply_transfer hn he scalar.le herr htransfer

end
end Global366.Fixed
#print axioms Global366.Fixed.energy
#print axioms Global366.Fixed.trace192
#check Global366.Fixed.apply_at
#print axioms Global366.Fixed.apply_at
