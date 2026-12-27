import GainSlot

/-! The exact algebra of packet dispersion, scalar residue and
archimedean error. The identities hold for any supplied functionals A
and C. No inequality or existence of an admissible presentation follows. -/
namespace Global366.GainLink.Packet
open NumberField Finset RealLocal MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {G I P S L : Type} [Fintype G] [Fintype I] [Fintype P] [Fintype S] [Fintype L]
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {T : Family K} {n : ℕ}

structure Data (G P S L : Type) where
  marked : P → L → G → ℝ → Prop
  scalar : S → Profile G
  share : L → ℝ
  A : Profile G → ℝ
  C : Profile G → ℝ
  logdet : ℝ
  Λ : ℝ

variable (d : Data G P S L)
def leaf (j : P) (l : L) : Profile G := fun g u => if d.marked j l g u then 1 else 0
def packet (j : P) : Profile G := fun g u => ∑ l, leaf d j l g u

variable (e D : ℝ)

def energy (z : Profile G) :=
  d.A z + D/2 * R2 z + B z * R z / e - d.C z

def leafCost (j : P) := ∑ l, energy d e D (leaf d j l) / d.share l
def dispersion := ∑ j, (leafCost d e D j - energy d e D (packet d j))
def residue := ∑ k, energy d e D (d.scalar k)
def archError (target : ℝ) :=
  (∑ j, d.A (packet d j)) - (∑ k, d.A (d.scalar k)) - target
def metricError (vol : ℝ) :=
  d.logdet + Real.log d.Λ * (∑ j, R (packet d j)) - vol

def packetTerm :=
  ∑ j, (d.C (packet d j) - B (packet d j) * R (packet d j) / e + leafCost d e D j)
def scalarTerm := ∑ k, R (d.scalar k) / e * B (d.scalar k)
def scalarContact := ∑ k, d.C (d.scalar k)

omit [Fintype S] in
theorem packet_split :
    packetTerm d e D =
    (∑ j, d.A (packet d j)) + D/2 * (∑ j, R2 (packet d j)) + dispersion d e D := by
  rw [packetTerm,dispersion,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [energy]
  ring

omit [Fintype P] [Fintype L] in
theorem scalar_split :
    residue d e D =
    (∑ k, d.A (d.scalar k)) + D/2 * (∑ k, R2 (d.scalar k)) +
      scalarTerm d e - scalarContact d := by
  rw [residue,scalarTerm,scalarContact,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [energy]
  ring

theorem costs_cancel (target vol mass : ℝ)
    (h : (∑ j, R2 (packet d j)) = e * mass + ∑ k, R2 (d.scalar k)) :
    scalarTerm d e + packetTerm d e D +
        (d.logdet + Real.log d.Λ * ∑ j, R (packet d j)) - scalarContact d =
      target + e * D/2 * mass + vol +
        (dispersion d e D + residue d e D + archError d target + metricError d vol) := by
  rw [packet_split,scalar_split,h,archError,metricError]
  ring

end
end Global366.GainLink.Packet
#print axioms Global366.GainLink.Packet.packet_split
#print axioms Global366.GainLink.Packet.scalar_split
#print axioms Global366.GainLink.Packet.costs_cancel
