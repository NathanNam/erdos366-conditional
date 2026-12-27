import EnergyTotal
import EnergyWindowStable

/-! The one-mark form of a weighted comparison, in actual slot energies.
This is a hypothesis at the level of specialized pivot volumes. -/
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

namespace Presentation
variable (d : Presentation x y P S L n) (Y : System K (Module.finrank ℚ K) n)

def packetCosts :=
  ∑ j, (d.mesh.C (counts d.marked j) -
    B (counts d.marked j) * R (counts d.marked j) / (Module.finrank ℚ K:ℝ) +
    ∑ l, d.mesh.value (indicator d.marked j l) / ((2:ℝ)^d.depth l)⁻¹)

def statement (T : Family K) (t : (K →ₐ[ℚ] ℂ) → P → ℝ) : Prop :=
  let e : ℝ := Module.finrank ℚ K
  let Δ := (n:ℝ) * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  (∑' p, d.volumePrime Y p) ≤
    Δ * (Bsym - e * gram n) + (∑ k, R (d.scalar k) / e * B (d.scalar k)) +
    e * (∑' p, metricFlags T n p) + d.packetCosts +
    (d.rows.logdet + frameFee (counts d.marked) t)

def Weighted (T : Family K) : Prop :=
  ∀ t, WeightedBound d.rows t → d.statement Y T t

theorem frame (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (he : Even n) (hw : d.Weighted Y T) :
    Frame d.data Y T := by
  have hw' := hw _ (weighted_of_operator d.rows d.bound)
  unfold statement at hw'
  rw [(d.volume_sum Y h ht hy he).tsum_eq,frameFee_const] at hw'
  exact hw'

def WithinBudget : Prop :=
  errors d.data x y n ≤ 0.027165 * (Module.finrank ℚ K * Orders.J n)

theorem spectral (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ)
    (h : Nonrational x y) (ht : Wdata x y T) (hy : RepresentsFamily Y x y T)
    (hn : 0 < n) (he : Even n) (hw : d.Weighted Y T) :
    GainLink.charge T ≤ GainLink.allowance x y + factor n / Orders.J n *
      (Mesh.traceMesh.value (common K) / Module.finrank ℚ K) +
      errors d.data x y n / (Module.finrank ℚ K * Orders.J n) := by
  have hf := d.frame Y h ht hy he hw
  have hsym := (frame_iff d.data Y x y T he d.mass).mp hf
  have heq : Mesh.traceMesh.value (common K) = W 191 unitGrid (common K) :=
    (Mesh.trace_value hi).trans (common_energy hi).symm
  rw [heq]
  exact (transfer_concrete Y hi h ht hy hn he _).mp hsym

theorem comparison (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ)
    (h : Nonrational x y) (ht : Wdata x y T) (hy : RepresentsFamily Y x y T)
    (hn : 0 < n) (he : Even n) (hw : d.Weighted Y T) (hb : d.WithinBudget) :
    GainLink.charge T ≤ GainLink.allowance x y + 0.051 := by
  have hsp := d.spectral Y hi h ht hy hn he hw
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hdeg : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hfrac := (div_le_iff₀ (mul_pos hdeg hj)).mpr (show errors d.data x y n ≤ _ from hb)
  have htr : factor n / Orders.J n < 6 := (Orders.trace_factor hn).2
  have hp : 0 ≤ factor n / Orders.J n := by unfold RealLocal.factor; positivity
  have hval : Mesh.traceMesh.value (common K) / Module.finrank ℚ K ≤ 0.0039725 := by
    rw [Mesh.trace_value hi,mul_div_cancel_left₀ _ hdeg.ne']
    exact Fixed.source_limit
  linarith only [hsp,hfrac,htr,mul_le_mul_of_nonneg_left hval hp]

end Presentation
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Presentation.frame
#check Global366.SlotEnergy.Presentation.spectral
#print axioms Global366.SlotEnergy.Presentation.spectral
#print axioms Global366.SlotEnergy.Presentation.comparison
