import BriefSlack
import BriefOrders

/-! Consequences of the E2 transfer bound, with four errors in their
original units. Constructing an admissible presentation and proving its
volume estimate remain separate mathematical tasks. -/
namespace Global366
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Budget
open Orders
variable {n e : ℕ} {W disp res gamma met : ℝ}

/-- A flexible one-sided budget, retaining the full error available
at degree n through the factor 6n/(n+2). -/
theorem exact_budget {w ε : ℝ}
    (hn : 0 < n) (he : 0 < e) (hw : W ≤ w)
    (herr : disp + res + gamma + met ≤ ε * (e * J n)) :
    (n+1:ℝ)*n^2/J n * W + (disp + res + gamma + met)/(e*J n) ≤
      6*n/(n+2:ℝ) * w + ε := by
  have hj : 0 < J n := by unfold J; positivity
  have htrace := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (n+1:ℝ)*n^2/J n)
  rw [← (trace_factor hn).1]
  exact add_le_add htrace ((div_le_iff₀ (by positivity : 0 < e * J n)).mpr herr)

theorem uniform_budget {w ε : ℝ}
    (hn : 0 < n) (he : 0 < e) (hw : W ≤ w) (hp : 0 < w)
    (herr : disp + res + gamma + met ≤ ε * (e * J n)) :
    (n+1:ℝ)*n^2/J n * W + (disp + res + gamma + met)/(e*J n) < 6*w + ε := by
  apply (exact_budget hn he hw herr).trans_lt
  rw [← (trace_factor hn).1]
  exact add_lt_add_left (mul_lt_mul_of_pos_right (trace_factor hn).2 hp) _

/-- The one-sided error uses only an upper bound on trace energy. -/
theorem split (hn : 0 < n) (he : 0 < e) (hw : W ≤ 0.004)
    (herr : disp + res + gamma + met ≤ 0.027 * (e * J n)) :
    (n+1:ℝ)*n^2/J n * W + (disp + res + gamma + met)/(e*J n) < 0.051 := by
  exact (uniform_budget hn he hw (by norm_num) herr).trans_eq (by norm_num)

theorem split_abs (hn : 0 < n) (he : 0 < e) (hw : |W| ≤ 0.004)
    (herr : disp + res + gamma + met ≤ 0.027 * (e * J n)) :
    (n+1:ℝ)*n^2/J n * W + (disp + res + gamma + met)/(e*J n) < 0.051 :=
  split hn he ((le_abs_self W).trans hw) herr

/-- At a given mark, this is the numerical implication from the E2
transfer inequality. The premise retains the signed energy and all
four errors. It gives no existence statement for the underlying rows. -/
theorem apply_transfer_budget {w ε : ℝ} {E : Type} [Field E] [NumberField E] {x y : E} {T : Family E}
    (hn : 0 < n) (he : 0 < e) (hw : W ≤ w) (hp : 0 < w) (hb : 6*w + ε ≤ 0.051)
    (herr : disp + res + gamma + met ≤ ε * (e * J n))
    (htransfer : (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + (n+1:ℝ)*n^2/J n * W +
        (disp + res + gamma + met)/(e*J n)) :
    (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + 0.051 := by
  linarith only [htransfer,uniform_budget hn he hw hp herr,hb]

theorem apply_transfer {E : Type} [Field E] [NumberField E] {x y : E} {T : Family E}
    (hn : 0 < n) (he : 0 < e) (hw : W ≤ 0.004)
    (herr : disp + res + gamma + met ≤ 0.027 * (e * J n))
    (htransfer : (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + (n+1:ℝ)*n^2/J n * W +
        (disp + res + gamma + met)/(e*J n)) :
    (∑' p, (sourceGain T p - sourceCost T p)) ≤
      Rsource * projective x y + Asource/2 + 0.051 :=
  apply_transfer_budget hn he hw (by norm_num) (by norm_num) herr htransfer

end Budget

/-- Every field of the application already has no real embeddings. -/
theorem cover_imaginary {E : Type} [Field E] {Z : E} (hz : Z^2+Z+1=0)
    (φ : E →+* ℂ) : ¬NumberField.ComplexEmbedding.IsReal φ := by
  intro hr
  let f := NumberField.ComplexEmbedding.IsReal.embedding hr
  have h : f Z ^ 2 + f Z + 1 = 0 := by simpa using congrArg f hz
  nlinarith only [h,sq_nonneg (2 * f Z + 1)]

def ImaginaryStableSlack (δ : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    (∀ φ : E →+* ℂ, ¬ NumberField.ComplexEmbedding.IsReal φ) →
    ∀ (x y : E), Nonrational x y → ∀ T : Family E, Wdata x y T → Stable x y T →
    (∑' p, (sourceGain T p - sourceCost T p)) ≤ Rsource * projective x y + Asource/2 + δ

theorem box_of_imaginary_slack {δ : ℝ} (q : ImaginaryStableSlack δ) (hd : δ ≤ 0.051) :
    Comparison200 := by
  intro a E _ _ _ e u S hi
  dsimp only
  obtain ⟨_,_,_,_,_,hz,_,hne,ho⟩ := hi
  have hn := nonrational hne
  obtain ⟨T,ht,he,_⟩ := grid_maximum hn S
  rw [← he,relaxedTarget]
  have h0 : 0 ≤ tail200 a := le_max_left ..
  by_contra! hf
  obtain ⟨U,hw,hs,hg⟩ := stable_extension_excess hn ho ht (by linarith only [hf,h0])
  linarith only [hf,hg,h0,hd,q E (cover_imaginary hz) _ _ hn U hw hs]

theorem finish_imaginary_slack (q : ImaginaryStableSlack 0.051)
    (scan : Weighted93.Predecessors200) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  finish_direct (box_of_imaginary_slack q le_rfl) scan

end
end Global366
#print axioms Global366.Budget.exact_budget
#print axioms Global366.Budget.uniform_budget
#print axioms Global366.Budget.apply_transfer_budget
#print axioms Global366.Budget.split
#print axioms Global366.Budget.split_abs
#print axioms Global366.Budget.apply_transfer
#print axioms Global366.cover_imaginary
#print Global366.ImaginaryStableSlack
#print axioms Global366.box_of_imaginary_slack
#check Global366.finish_imaginary_slack
#print axioms Global366.finish_imaginary_slack
