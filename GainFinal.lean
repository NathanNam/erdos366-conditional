import GainTransfer
import BriefSlackBudget

/-! Exact remaining symmetric inequality at the available error allowance.
No existence of a packet presentation or global upper bound is asserted. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {v : PPlace K p.val} {t : Test p} {T : Family K} {n e : ℕ}

variable (Y : System K (Module.finrank ℚ K) n)


theorem after_errors (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (hn : 0 < n) (he : Even n)
    {disp res gamma met : ℝ}
    (hblock : lhs Y ≤ rhs x y T n + (disp + res + gamma + met))
    (herr : disp + res + gamma + met ≤ 0.027165 * (Module.finrank ℚ K * Orders.J n)) :
    charge T ≤ allowance x y + 0.051 :=
  Fixed.from_transfer (x:=x) (y:=y) (T:=T) hn Module.finrank_pos herr
    ((transfer_iff Y h ht hy hn he _).mp hblock)

/-- The single outstanding upper bound, after scalar cancellation.
The four errors are budgeted in the original, unnormalized units. -/
def BlockEstimate : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    (∀ φ : E →+* ℂ, ¬ NumberField.ComplexEmbedding.IsReal φ) →
    ∀ (x y : E), Nonrational x y → ∀ T : Family E, Wdata x y T → Stable x y T →
    ∃ n : ℕ, 0 < n ∧ Even n ∧
      ∃ Z : System E (Module.finrank ℚ E) n, RepresentsFamily Z x y T ∧
        lhs Z ≤ rhs x y T n + 0.027165 * (Module.finrank ℚ E * Orders.J n)

theorem block_iff_slack (h : Nonrational x y) (ht : Wdata x y T)
    (hn : 0 < n) (he : Even n) :
    (∃ Z : System K (Module.finrank ℚ K) n, RepresentsFamily Z x y T ∧
        lhs Z ≤ rhs x y T n + 0.027165 * (Module.finrank ℚ K * Orders.J n)) ↔
      charge T ≤ allowance x y + factor n / Orders.J n * Fixed.WQ + 0.027165 := by
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hd : 0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
  have hh := mul_div_cancel_right₀ (0.027165 : ℝ) (mul_pos hd hj).ne'
  constructor
  · rintro ⟨Z,hZ,hs⟩
    rw [transfer_iff Z h ht hZ hn he, hh] at hs
    exact hs
  · intro hs
    obtain ⟨Z,hZ⟩ := family_exists ht n
    exact ⟨Z,hZ,by rw [transfer_iff Z h ht hZ hn he,hh]; exact hs⟩

theorem comparison (hb : BlockEstimate) : ImaginaryStableSlack 0.051 := by
  intro E _ _ _ hi x y h T ht hs
  obtain ⟨n,hn,he,Z,hZ,hb'⟩ := hb E hi x y h T ht hs
  have hsl := (block_iff_slack h ht hn he).mp ⟨Z,hZ,hb'⟩
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have htr : factor n / Orders.J n < 6 := (Orders.trace_factor hn).2
  have hp : 0 ≤ factor n / Orders.J n := by unfold RealLocal.factor; positivity
  have hw := mul_le_mul_of_nonneg_left Fixed.source_limit hp
  change charge T ≤ allowance x y + 0.051
  linarith only [hsl,htr,hw]

theorem erdos366 (hb : BlockEstimate) (scan : Weighted93.Predecessors200) :
    ¬∃ m : ℕ, 0<m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  finish_imaginary_slack (comparison hb) scan

end
end Global366.GainLink
#print Global366.GainLink.BlockEstimate
#print axioms Global366.GainLink.after_errors
#print axioms Global366.GainLink.block_iff_slack
#print axioms Global366.GainLink.comparison
#check Global366.GainLink.erdos366
#print axioms Global366.GainLink.erdos366
