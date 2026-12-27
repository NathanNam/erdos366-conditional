import GainBalance
import GainEnergy
import GainFinal

/-! End of the transfer argument. Frame is the numerical inequality
after specializing the weighted-frames comparison and identifying
all the local terms. We neither assume nor assert that arbitrary Data
qualify for that comparison. -/
namespace Global366.GainLink.Packet
open NumberField Finset RealLocal MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {G I P S L : Type} [Fintype G] [Fintype I] [Fintype P] [Fintype S] [Fintype L]
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {T : Family K} {n : ℕ}

abbrev Aut (K : Type) [Field K] [NumberField K] := K ≃ₐ[ℚ] K

def target (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (Module.finrank ℚ K:ℝ) * (factor n * Fixed.intervalA + Orders.J n/2 * Asource)

variable (d : Data (Aut K) P S L) (Y : System K (Module.finrank ℚ K) n)

def errors (x y : K) (n : ℕ) :=
  let e : ℝ := Module.finrank ℚ K
  dispersion d e (fieldDisc K) + residue d e (fieldDisc K) +
    archError d (target K n) + metricError d (metricInfinity x y n (fun _ _ _ => 0))

def Frame (T : Family K) : Prop :=
  let e : ℝ := Module.finrank ℚ K
  let Δ := n * Fixed.intervalR
  let Bsym := e * (n+1:ℝ) * (n * Fixed.intervalB)
  lhs Y + scalarContact d ≤
    Δ * (Bsym - e * gram n) + scalarTerm d e +
    e * (∑' p, metricFlags T n p) + packetTerm d e (fieldDisc K) +
    (d.logdet + Real.log d.Λ * ∑ j, R (packet d j))

structure MassConditions (n : ℕ) : Prop where
  levels : Balanced (packet d) d.scalar n
  packets : ∀ j, FiniteMass (packet d j)
  scalars : ∀ k, FiniteMass (d.scalar k)

theorem frame_iff (x y : K) (T : Family K) (he : Even n) (hm : MassConditions d n) :
    Frame d Y T ↔ lhs Y ≤ rhs x y T n + errors d x y n := by
  have hbal := square_balance he hm.levels hm.packets hm.scalars
  rw [← Nat.card_eq_fintype_card,show Nat.card (Aut K) = Module.finrank ℚ K from
    IsGalois.card_aut_eq_finrank ℚ K] at hbal
  have ha := costs_cancel d (Module.finrank ℚ K) (fieldDisc K) (target K n)
    (metricInfinity x y n (fun _ _ _ => 0)) (squareIntegral n) hbal
  unfold target at ha
  unfold Frame rhs errors target
  dsimp only
  constructor <;> intro h <;> linarith only [ha,h]

theorem spectral_iff (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (hn : 0 < n) (he : Even n) (hm : MassConditions d n) :
    Frame d Y T ↔ charge T ≤ allowance x y + factor n/Orders.J n * Fixed.WQ +
         errors d x y n / (Module.finrank ℚ K * Orders.J n) :=
  (frame_iff d Y x y T he hm).trans (transfer_iff Y h ht hy hn he _)

theorem transfer (h : Nonrational x y) (ht : Wdata x y T)
    (hy : RepresentsFamily Y x y T) (hn : 0 < n) (he : Even n) (hm : MassConditions d n)
    (hframe : Frame d Y T)
    (herror : errors d x y n ≤ 0.027165 * (Module.finrank ℚ K * Orders.J n)) :
    charge T ≤ allowance x y + 0.051 :=
  after_errors Y h ht hy hn he ((frame_iff d Y x y T he hm).mp hframe) herror

end
end Global366.GainLink.Packet
#print Global366.GainLink.Packet.Frame
#print axioms Global366.GainLink.Packet.frame_iff
#check Global366.GainLink.Packet.spectral_iff
#print axioms Global366.GainLink.Packet.spectral_iff
#print axioms Global366.GainLink.Packet.transfer
