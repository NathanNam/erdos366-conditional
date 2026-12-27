import ExactArch
import Scale93
import Pivot93

/- A concrete corollary to target. No quantified real gain table, no
   realization predicate and no assumptions on the multiplicities.
   This is NOT a definition of the general Fontaine pivot theorem.
   Its mathematical derivation from that theorem is in Derivation.md. -/
namespace Profile366
noncomputable section
open Real Finset Spectral93
set_option autoImplicit false
set_option maxHeartbeats 750000

abbrev Pair := ℝ × ℝ
abbrev Plan := ℕ → Pair × Pair

def both (c d : ℝ) (w : Pair) : ℝ :=
  integrated c d |w.1| (4/3) + integrated c d |w.2| 12

def bonus (w : ℝ) : ℝ := (3/8)*max 0 (min 1 (7/4-4*|w|))

def binary (m : ℕ) (w h : Pair) : ℝ :=
  if m=0 then Pivot93.twoEnvelope 1 (7/16)
  else if m=3 then Pivot93.twoEnvelope (1/2) (3/4)
  else if m=4 then both (3/2) 1 w/2
  else if m=5 then (both (7/4) (1/2) w + bonus w.1 + bonus w.2)/2
  else if m=6 then both 2 1 w/2
  else (both ((m:ℝ)-4) (m-5:ℝ) w + 3*both 2 1 h)/8

def ternary (m r : ℕ) (w : Pair) : ℝ :=
  if m=0 then
    if r=0 then (Pivot93.threeEnvelope (1/2)+3*Pivot93.threeEnvelope (7/6))/4
    else Pivot93.threeEnvelope 1
  else
    (1 + integrated ((m:ℝ)-3/2) ((m:ℝ)-5/2) |w.1| (4/3)
       + integrated ((m:ℝ)-1/2) ((m:ℝ)-3/2) |w.2| 12
       + 6*Pivot93.threeEnvelope (7/6))/8

def irregular (m r : ℕ) : Prop := m=1 ∨ m=2 ∨ r=1
instance (m r : ℕ) : Decidable (irregular m r) := by unfold irregular; infer_instance

def score (p m r : ℕ) (w : Pair × Pair) : ℝ :=
  if irregular m r then
    if p=2 then (if m=2 then -3/32 else -1/2)
    else if p=3 then (if m=2 then -4/5 else -1)
    else if r=1 then -2/5 else ((m:ℝ)-3)/5
  else if p=2 then binary m w.1 w.2
  else if p=3 then ternary m r w.1
  else if m=0 then 0 else both m (m-1:ℝ) w.1/8

def primes (a b : ℕ) := insert 2 (insert 3 (a.primeFactors ∪ b.primeFactors))

def localSum (a b : ℕ) (w : Plan) : ℝ :=
  ∑ p ∈ primes a b, score p (a.factorization p) (b.factorization p) (w p) * log p

def contact : ℝ := 11/12*log 2 + 4/15*log 3
def mass : ℝ := 4/3

/-- The fixed profile has reciprocal intervals (1/5,4/15), (4/15,4/5),
    (4/5,1) and orders 1,2,1. Quantify over BOTH orientations and all
    weights, with no local restrictions on either integer. -/
def QuarticProfile : Prop :=
  ∀ a b : ℕ, 36 ≤ a → (a+1=b ∨ b+1=a) → ∀ w : Plan,
    mass/2 * localSum a b w - contact/2 ≤
      mass/2 * arch a b + (Spectral93.C + Dplus)/2

theorem upper (q : QuarticProfile) {a b : ℕ} (ha : 2^60 ≤ a)
    (adj : a+1=b ∨ b+1=a) (w : Plan) :
    localSum a b w ≤ log a/12 + log 2/2 + log 3/2 + 0.010 - 0.6435 := by
  have h := q a b (by omega) adj w
  unfold contact mass at h
  linarith only [h,arch_upper (b:=b) ha,Spectral93.fee_bound]

end
end Profile366
#print Profile366.QuarticProfile
#print axioms Profile366.upper
