import EnergyDirect
import EnergyExample

/-! The four-error ceiling for the direct proof and an unconditional
example of regular rows at each degree. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {x y : K} {T : Family K}


omit [IsGalois ℚ K] in
theorem regular_example (h : Nonrational x y) (n : ℕ) :
    ∃ d : Presentation x y (Aut K × Fin (n+1)) Empty (Fin (2^(3*n+1))) n,
      d.Regular ∧ d.rows.logdet = 0 := by
  obtain ⟨d,hz,he⟩ := diagonal_presentation h n
  refine ⟨d,?_,hz⟩
  intro g m hm u hu
  have ha := d.mesh.positive.trans_le
    (d.mesh.increasing.monotoneOn (Nat.zero_le _) hm.le (Nat.zero_le m))
  exact he g _ _ (ha.trans_le hu.1) ha

def BlockAt (δ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y → ∀ T : Family F, Wdata x y T → Stable x y T →
    ∃ n : ℕ, 0 < n ∧ Even n ∧
      ∃ Y : System F (Module.finrank ℚ F) n, RepresentsFamily Y x y T ∧
        lhs Y ≤ rhs x y T n + δ * (Module.finrank ℚ F * Orders.J n)

theorem allowance_of_block {δ : ℝ} (hb : BlockAt δ) :
    ImaginaryStableSlack (6 * 0.0039725 + δ) := by
  intro F _ _ _ hi x y h T ht hs
  obtain ⟨n,hn,he,Y,hy,hb'⟩ := hb F hi x y h T ht hs
  rw [transfer_iff Y h ht hy hn he] at hb'
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hd : 0 < (Module.finrank ℚ F:ℝ) := by exact_mod_cast Module.finrank_pos
  rw [mul_div_cancel_right₀ _ (mul_pos hd hj).ne'] at hb'
  have htr : factor n / Orders.J n < 6 := (Orders.trace_factor hn).2
  have hp : 0 ≤ factor n / Orders.J n := by unfold RealLocal.factor; positivity
  change GainLink.charge T ≤ GainLink.allowance x y + _
  linarith only [hb', htr, mul_le_mul_of_nonneg_left Fixed.source_limit hp]

theorem relaxed_block (hb : BlockAt 0.0275807) (scan : Weighted93.Predecessors200) :
    ¬∃ m : ℕ, 0<m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  direct_of_le (allowance_of_block hb) (by norm_num) scan

theorem old_block : BlockAt 0.027165 ↔ GainLink.BlockEstimate := Iff.rfl

theorem Presentation.relaxed (d : Presentation x y P S L n)
    (Y : System K (Module.finrank ℚ K) n)
    (h : Nonrational x y) (ht : Wdata x y T) (hy : RepresentsFamily Y x y T)
    (he : Even n) (hw : d.Weighted Y T)
    (hb : errors d.data x y n ≤ 0.0275807 * (Module.finrank ℚ K * Orders.J n)) :
    lhs Y ≤ rhs x y T n + 0.0275807 * (Module.finrank ℚ K * Orders.J n) := by
  have hf := (frame_iff d.data Y x y T he d.mass).mp (d.frame Y h ht hy he hw)
  exact hf.trans (add_le_add le_rfl hb)
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.regular_example
#print axioms Global366.SlotEnergy.allowance_of_block
#check Global366.SlotEnergy.relaxed_block
#print axioms Global366.SlotEnergy.relaxed_block
#print axioms Global366.SlotEnergy.old_block
#print axioms Global366.SlotEnergy.Presentation.relaxed
