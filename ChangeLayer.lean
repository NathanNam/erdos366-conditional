import ChangeRows
/-! The infimum in each branch is taken on the starting S-columns.
Earlier components of this same layer must vanish. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

namespace Extension
variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)

def values (k : ι → ℕ) (i : ι) (g : Fin e) : Set ℝ :=
  {x | ∃ v, C.ker k v ∧ (∀ l, l < g → C.read i (k i) v l = 0) ∧
    C.read i (k i) v g ≠ 0 ∧ ord p (C.read i (k i) v g) = x}

theorem scaled (s j : ℕ) (z : ℂ_[p]) (y : Fin e → ℂ_[p]) :
    (z • H.mix s j) *ᵥ y = H.mix s j *ᵥ (fun l => z*y l) := by
  rw [Matrix.smul_mulVec,← Matrix.mulVec_smul]
  rfl

variable [Fintype ι]

theorem layer {a k : ι → ℕ} (hc : C.Compatible a) (hs : C.Split k)
    (hb : B.Independent) (hk : (B.ker k).FG) {i : ι} (hi : k i < a i) :
    IsLeast (B.values k i) (sInf (B.values k i)) ∧
    (∀ g, IsLeast (C.values k i g) (sInf (C.values k i g))) ∧
    (∑ g, sInf (C.values k i g)) = (e:ℝ)*sInf (B.values k i) + ((k i:ℝ)+1/2)*H.D := by
  obtain ⟨z,hz,hmin,hshort,hall⟩ := B.image hb hk i
  let M := z • H.mix (B.slot i) (k i)
  have he (u : Fin e → Fin m → F.A) (hu : ∀ l, u l ∈ B.ker k)
      (y : Fin e → ℂ_[p]) (hy : ∀ l, B.read i (k i) (u l) = z*y l) :
      C.read i (k i) (H.pack u) = M *ᵥ y := by
    unfold M
    rw [C.compare hc hi u (fun l => hu l i),scaled,funext hy]
  have heq (g : Fin e) : C.values k i g = listValues M g := by
    ext x
    constructor
    · rintro ⟨v,hv,hg,hne,hx⟩
      obtain ⟨u,rfl⟩ := H.surj v
      have hu := (hs u).mp hv
      choose y hy hyy using fun l => hshort (u l) (hu l)
      rw [he u hu y hyy] at hg hne hx
      exact ⟨y,hy,hg,hne,hx⟩
    · rintro ⟨y,hy,hg,hne,hx⟩
      choose u hu hyy using fun l => hall (y l) (hy l)
      rw [← he u hu y hyy] at hg hne hx
      exact ⟨H.pack u,(hs u).mpr hu,hg,hne,hx⟩
  obtain ⟨hl,hcst⟩ := list_exact (H.scaled_det (B.slot i) (k i) hz)
  rw [hmin.csInf_eq]
  simp only [heq]
  exact ⟨hmin,hl,hcst⟩
end Extension

end
end Global366.Change

#print axioms Global366.Change.Extension.layer
