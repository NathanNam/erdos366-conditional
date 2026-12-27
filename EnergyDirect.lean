import EnergyEnd

/-! Apply the stable comparison directly to a completed family at a
single point. Neither a bound on the degree nor a grid of weights
is required. -/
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

open Profile366 Weighted93 Read366

def AtMark (x y : K) (δ : ℝ) : Prop :=
  ∀ U : Family K, Wdata x y U → Stable x y U →
    GainLink.charge U ≤ GainLink.allowance x y + δ

theorem finite_mark {δ : ℝ} (hδ : 0 ≤ δ) (q : AtMark x y δ)
    (hn : Nonrational x y) {B : Finset Nat.Primes} (ho : Off B x y)
    (ht : admissible B x y T) :
    gain B T ≤ Profile366.mass * height B x y + (Asource + Profile366.contact)/2 + δ := by
  obtain ⟨U,hu,he,hg⟩ := extend_data ho ht
  have hs : HasSum (fun p => sourceGain U p - sourceCost U p) (Global366.score U) :=
    (gain_summable hn hu).hasSum.sub (cost_sum hu)
  have hz : HasSum (netAt U) (Global366.score U + Profile366.contact/2) := by
    simpa only [net_eq] using hs.add (allContact.div_const 2)
  have hle := hz.summable.sum_le_tsum B hg
  rw [hz.tsum_eq] at hle
  have eq : (∑ p ∈ B, netAt U p) = gain B T := by
    apply sum_congr rfl
    intro p hp
    rw [netAt,he p hp]
  rw [eq] at hle
  by_cases h : Stable x y U
  · have hq := q U hu h
    rw [GainLink.charge,GainLink.allowance,hs.tsum_eq,Rsource_eq,height_eq B ho] at hq
    linarith only [hle,hq]
  · have hq := estimate_score.mp (unstable_estimate hn hu h)
    rw [height_eq B ho] at hq
    linarith only [hle,hq,hδ]

theorem direct_upper {a b : ℕ} (ha : 36 ≤ a) (h : Neighbours a b)
    {δ : ℝ} (hδ : 0 ≤ δ) (q : ImaginaryStableSlack δ) :
    Profile366.excess a b ≤ 3/2 * δ := by
  have hv : FlexPoint (orient a b) ((primes a b).subtype Nat.Prime) (δ - 1/600) := by
    intro E _ _ _ e Z u _ hz _ hn ho T ht
    have hnr := nonrational hn
    have he := finite_mark hδ
      (show AtMark _ _ δ from q E (cover_imaginary hz) _ _ hnr) hnr ho ht
    linarith only [he]
  linarith only [cover_step_flex ha h hv]

theorem direct_solution (q : ImaginaryStableSlack 0.0514157) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0<m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  obtain ⟨hw,_,ha⟩ := outside200 scan hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have hhi := direct_upper (by omega) h (by norm_num) q
  have hlo := violation200_strong ha.le h hw.le
  exact hlo.not_ge (hhi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (le_max_left ..)) (by norm_num)))

theorem direct_of_le {δ : ℝ} (q : ImaginaryStableSlack δ) (hd : δ ≤ 0.0514157)
    (scan : Predecessors200) : ¬∃ m : ℕ, 0<m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  apply direct_solution _ scan
  intro E _ _ _ hi x y h U hu hs
  exact (q E hi x y h U hu hs).trans (add_le_add le_rfl hd)
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.finite_mark
#check Global366.SlotEnergy.direct_upper
#print axioms Global366.SlotEnergy.direct_upper
#check Global366.SlotEnergy.direct_solution
#print axioms Global366.SlotEnergy.direct_solution
#print axioms Global366.SlotEnergy.direct_of_le
