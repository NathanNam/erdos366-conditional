import EnergyRowsInvariant
import GainStable
import EnergyCommon

/-! A block order, leading restrictions, and the dual norm estimate on
the actual matrix of packet rows. In transformed coordinates the dual
squared lengths in degree n are the binomial coefficients. -/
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

abbrev Coord (n : ℕ) (S : Type) := Fin (n+1) ⊕ S
def block : Coord n S → Option S := Sum.elim (fun _ => none) some

/-- The relative position of the symmetric block is unrestricted. -/
structure Triangular (r : RowSystem K P S n q f) (x y : K) where
  priority : Option S → ℕ
  unique : Function.Injective priority
  c : K
  d : K
  unimodular : x*d-y*c = 1
  later : ∀ g u, 0 < u → ∀ i, 0 < finalOrders f n g u i → ∀ j,
    priority (block i) < priority (block j) → r.finalRows g u i j = 0
  scalar : ∀ g u, 0 < u → ∀ s, 0 < f s g u →
    r.finalRows g u (.inr s) (.inr s) = 1
  leading : ∀ g u, 0 < u → ∀ i, 0 < finalOrders f n g u (.inl i) →
    ∀ j, r.finalRows g u (.inl i) (.inl j) =
      entry n i.val j.val (g.symm x) (g.symm y) (g.symm c) (g.symm d)

def euclideanRow (a : Coord n S → K) (τ : K →ₐ[ℚ] ℂ) : Coord n S → ℂ :=
  Sum.elim (fun j => ∑ i : Fin (n+1), τ (a (.inl i)) *
    entry n i.val j.val (hexA 1 0) (hexB 0) (hexA 0 1) (hexB 1))
    (fun s => τ (a (.inr s)))

def dualSquare (w : Coord n S → ℂ) : ℝ :=
  (∑ i : Fin (n+1), (n.choose i.val:ℝ) * ‖w (.inl i)‖^2) + ∑ s : S, ‖w (.inr s)‖^2

variable (r : RowSystem K P S n q f)

def evalRow (τ : K →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) (j : P) :=
  ∑ k, euclideanRow (r.packetRows j) τ k * w k

def OperatorBound (Λ : ℝ) : Prop :=
  1 ≤ Λ ∧ ∀ τ w, (∑ j, ‖evalRow r τ w j‖^2) ≤ Λ^2 * dualSquare w

def WeightedBound (t : (K →ₐ[ℚ] ℂ) → P → ℝ) : Prop :=
  (∀ τ j, 0 < t τ j) ∧
  (∀ τ τ' : K →ₐ[ℚ] ℂ, (∀ a, τ' a = star (τ a)) → ∀ j, t τ' j = t τ j) ∧
  ∀ τ w, (∑ j, (t τ j)^2 * ‖evalRow r τ w j‖^2) ≤ dualSquare w

omit [IsGalois ℚ K] in
theorem weighted_of_operator {Λ : ℝ} (h : OperatorBound r Λ) :
    WeightedBound r (fun _ _ => Λ⁻¹) := by
  have hpos := zero_lt_one.trans_le h.1
  refine ⟨fun _ _ => inv_pos.mpr hpos, fun _ _ _ _ => rfl, fun τ w => ?_⟩
  rw [← mul_sum,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < Λ^2)]
  exact h.2 τ w

def frameFee (q : P → Profile (Aut K)) (t : (K →ₐ[ℚ] ℂ) → P → ℝ) :=
  -∑ j, R (q j) * ((∑ τ, Real.log (t τ j)) / (Module.finrank ℚ K:ℝ))

omit [IsGalois ℚ K] in
theorem frameFee_const (q : P → Profile (Aut K)) (Λ : ℝ) :
    frameFee q (fun _ _ => Λ⁻¹) = Real.log Λ * ∑ j, R (q j) := by
  have he : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp only [frameFee,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,
    mul_div_cancel_left₀ _ he]
  simp only [Real.log_inv,mul_neg,sum_neg_distrib,neg_neg,← sum_mul]
  exact mul_comm ..

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.weighted_of_operator
#print axioms Global366.SlotEnergy.frameFee_const
