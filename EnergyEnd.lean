import EnergyTransport

/-! Two separate open targets. The comparison is a weighted inequality
on actual presentations. Existence of an inexpensive presentation does
not mention any finite flags or gains. -/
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


/-- A single finite partition, with constant final rows inside each cell.
Outside the mesh one may refine independently before supplying the data. -/
def Presentation.Regular (d : Presentation x y P S L n) : Prop :=
  ∀ g m, m < d.mesh.N → ∀ u ∈ Set.Ico (d.mesh.z m) (d.mesh.z (m+1)),
    d.rows.finalRows g u = d.rows.finalRows g (d.mesh.z m)

def Imaginary (F : Type) [Field F] : Prop :=
  ∀ φ : F →+* ℂ, ¬ ComplexEmbedding.IsReal φ

/-- An open, specialized weighted comparison in the grouped pivot model. -/
def WeightedComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y → ∀ T : Family F, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ Y : System F (Module.finrank ℚ F) n, RepresentsFamily Y x y T → d.Weighted Y T

def HasPacket (x y : K) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ Even n ∧
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (d : Presentation x y P S L n), d.Regular ∧ d.WithinBudget

def Packets : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : F, Nonrational x y →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
        (_ : Algebra F E) (_ : IsScalarTower ℚ F E),
          Imaginary E ∧ HasPacket (incl F E x) (incl F E y)

theorem local_comparison (hc : WeightedComparison) (hp : HasPacket x y)
    (hi : Imaginary K) (h : Nonrational x y) (ht : Wdata x y T) (hs : Stable x y T) :
    GainLink.charge T ≤ GainLink.allowance x y + 0.051 := by
  obtain ⟨n,hn,he,P,S,L,_,_,_,d,hr,hb⟩ := hp
  obtain ⟨Y,hy⟩ := family_exists ht n
  have hw := hc K hi x y h T ht ((slotStable_iff h).mpr hs) n hn he P S L d hr Y hy
  exact d.comparison Y hi h ht hy hn he hw hb

theorem global_comparison (hc : WeightedComparison) (hp : Packets)
    (hl : LocalTransport) : ImaginaryStableSlack 0.051 := by
  intro F _ _ _ hi x y h T ht hs
  obtain ⟨E,_,_,_,_,_,hi',hb⟩ := hp F hi x y h
  obtain ⟨U,hu,hsu,hc'⟩ := family_lift E hl h ht hs
  have hh := local_comparison hc hb hi' (nonrational_lift E h) hu hsu
  rw [hc',allowance_lift] at hh
  exact hh

theorem erdos366 (hc : WeightedComparison) (hp : Packets) (hl : LocalTransport)
    (scan : Weighted93.Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  finish_imaginary_slack (global_comparison hc hp hl) scan

theorem same_field (hc : WeightedComparison)
    (hp : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
      ∀ x y : F, Nonrational x y → HasPacket x y)
    (scan : Weighted93.Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  apply finish_imaginary_slack _ scan
  intro F _ _ _ hi x y h T ht hs
  exact local_comparison hc (hp F hi x y h) hi h ht hs

end
end Global366.SlotEnergy
#print Global366.SlotEnergy.WeightedComparison
#print Global366.SlotEnergy.HasPacket
#print Global366.SlotEnergy.Packets
#print axioms Global366.SlotEnergy.local_comparison
#print axioms Global366.SlotEnergy.global_comparison
#check Global366.SlotEnergy.erdos366
#print axioms Global366.SlotEnergy.erdos366
#print axioms Global366.SlotEnergy.same_field
