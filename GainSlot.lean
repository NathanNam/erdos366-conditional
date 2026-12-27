import GainTransfer

/-! Scalar and packet orders, with the ordinary slot measures of the
comparison. No existence or energy bounds are assumed here. -/
namespace Global366.GainLink.Packet
open NumberField Finset RealLocal MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {G I P S L : Type} [Fintype G] [Fintype I] [Fintype P] [Fintype S] [Fintype L]
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {T : Family K} {n : ℕ}

abbrev Profile (G : Type) := G → ℝ → ℕ

def R (q : Profile G) := ∑ g, ∫ u in Set.Ioi (0:ℝ), (q g u:ℝ)/u^2
def B (q : Profile G) := ∑ g, ∫ u in Set.Ioi (0:ℝ), (q g u:ℝ)/u
def R2 (q : Profile G) := ∑ g, ∫ u in Set.Ioi (0:ℝ), (q g u:ℝ)^2/u^2

def FiniteMass (q : Profile G) : Prop :=
  ∀ g, IntegrableOn (fun u => (q g u:ℝ)^2/u^2) (Set.Ioi (0:ℝ))

def bundleSquares (q : I → Profile G) (g : G) (u : ℝ) :=
  (∑ i, (q i g u:ℝ)^2)/u^2

omit [Fintype G] in
theorem mass_integrable {q : I → Profile G} (hq : ∀ i, FiniteMass (q i)) (g : G) :
    IntegrableOn (bundleSquares q g) (Set.Ioi (0:ℝ)) := by
  unfold bundleSquares
  simp only [sum_div]
  exact integrable_finsetSum _ (fun i _ => hq i g)

theorem mass_sum {q : I → Profile G} (hq : ∀ i, FiniteMass (q i)) :
    ∑ i, R2 (q i) = ∑ g, ∫ u in Set.Ioi (0:ℝ), bundleSquares q g u := by
  simp only [R2,bundleSquares,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [integral_finsetSum _ (fun i _ => hq i g)]

/-- Equality of dimensions at each positive level in each slot,
excluding a null set of frequencies per automorphism. -/
def Balanced (q : P → Profile G) (f : S → Profile G) (n : ℕ) : Prop :=
  ∀ g, ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)), ∀ b : ℕ, 0 < b →
    (∑ j, if b ≤ q j g u then (1:ℝ) else 0) =
    (∑ i : Fin (n+1), if b ≤ Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i.val
      then (1:ℝ) else 0) + ∑ k, if b ≤ f k g u then (1:ℝ) else 0

end
end Global366.GainLink.Packet
#print axioms Global366.GainLink.Packet.mass_integrable
#print axioms Global366.GainLink.Packet.mass_sum
