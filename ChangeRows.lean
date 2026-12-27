import ChangeFrame
import ChangeImage

/-! Fractional row comparison before taking infima. Equality in
the thickening suffices. Denominators in the two rings may differ. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

theorem output_congr (P : Point p S) (j : ℕ) {x b y c : S}
    (hb : P.θ b ≠ 0) (hc : P.θ c ≠ 0) (hx : P.ξ^j ∣ x)
    (h : P.ξ^(j+1) ∣ x*c-y*b) :
    P.ξ^j ∣ y ∧ output P j b x = output P j c y := by
  have hy : P.ξ^j ∣ y := by
    have he := dvd_sub (dvd_mul_of_dvd_left hx c)
      ((pow_dvd_pow P.ξ (Nat.le_succ j)).trans h)
    rwa [sub_sub_cancel,mul_comm y,(P.cancel hb)] at he
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  rw [hv,hw,mul_assoc,mul_assoc _ w,← mul_sub,pow_succ,(P.reg.pow _).dvd_cancel_left] at h
  have hd := (P.ker _).mpr h
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at hd
  exact ⟨⟨w,hw⟩,by rw [output,output,divide_eq _ _ hv,divide_eq _ _ hw,
    div_eq_div_iff hb hc,hd]⟩

structure Extension (H : Frame F S e) (B : Rows F ι m) where
  row : ι → Fin e → Fin m → S
  den : ι → Fin e → S
  hn : ∀ i g, (H.branch (B.slot i) g).θ (den i g) ≠ 0

namespace Extension
variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)

def Compatible (a : ι → ℕ) : Prop :=
  ∀ i g r, (H.branch (B.slot i) g).ξ ^ a i ∣
    C.row i g r * H.up (B.den i) - H.up (B.row i r) * C.den i g

def ker (k : ι → ℕ) (v : Fin m → S) :=
  ∀ i g, (H.branch (B.slot i) g).ξ ^ k i ∣ dot (C.row i g) v

def read (i : ι) (j : ℕ) (v : Fin m → S) (g : Fin e) :=
  output (H.branch (B.slot i) g) j (C.den i g) (dot (C.row i g) v)

theorem compare {a : ι → ℕ} (hc : C.Compatible a) {i : ι} {j : ℕ}
    (hj : j < a i) (u : Fin e → Fin m → F.A)
    (hu : ∀ l, (B.pt i).ξ^j ∣ dot (B.row i) (u l)) :
    C.read i j (H.pack u) =
      H.mix (B.slot i) j *ᵥ (fun l => B.read i j (u l)) := by
  funext g
  have h := H.mix_formula (B.slot i) j g (B.row i) (B.den i) u hu
  have hb : (H.branch (B.slot i) g).θ (H.up (B.den i)) ≠ 0 := by
    rw [H.restrict]
    exact B.hn i
  have he : (H.branch (B.slot i) g).ξ^(j+1) ∣
      dot (H.up ∘ B.row i) (H.pack u)*C.den i g - dot (C.row i g) (H.pack u)*H.up (B.den i) := by
    rw [dot,dot,sum_mul,sum_mul,← sum_sub_distrib]
    apply dvd_sum
    intro r _
    rw [Function.comp_apply,mul_right_comm,mul_right_comm (C.row i g r),← sub_mul,← neg_sub]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr ((pow_dvd_pow _ hj).trans (hc i g r))) _
  exact (output_congr _ j hb (C.hn i g) h.1 he).2.symm.trans h.2

variable [DecidableEq ι]
theorem next (k : ι → ℕ) (i : ι) (v : Fin m → S) :
    C.ker (Rows.inc k i) v ↔ C.ker k v ∧ ∀ g, C.read i (k i) v g = 0 := by
  have eq (h : C.ker k v) (g : Fin e) :
      C.read i (k i) v g = 0 ↔
        (H.branch (B.slot i) g).ξ^(k i+1) ∣ dot (C.row i g) v := by
    rw [read,output,(H.branch (B.slot i) g).next_iff (k i) (divided _ _ (h i g)),div_eq_zero_iff]
    exact or_iff_left (C.hn i g)
  constructor
  · intro h
    have hv : C.ker k v := fun l g =>
      (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (h l g)
    exact ⟨hv,fun g => (eq hv g).mpr (by simpa only [Rows.inc,ite_true] using h i g)⟩
  · rintro ⟨hv,hz⟩ l g
    by_cases hl : l=i
    · subst l
      simpa only [Rows.inc,ite_true] using (eq hv g).mp (hz g)
    · simpa [Rows.inc,hl] using hv l g

def Split (k : ι → ℕ) : Prop := ∀ u, C.ker k (H.pack u) ↔ ∀ l, u l ∈ B.ker k

omit [DecidableEq ι] in
theorem start : C.Split 0 := by
  intro u
  simp [ker,Rows.ker_zero]

theorem advance {a k : ι → ℕ} (hc : C.Compatible a) (h : C.Split k)
    {i : ι} (hi : k i < a i) : C.Split (Rows.inc k i) := by
  intro u
  rw [C.next,h u]
  simp only [B.next]
  rw [forall_and]
  exact and_congr_right fun hu => by rw [C.compare hc hi u (fun l => hu l i),H.inject]

end Extension

end
end Global366.Change

#print axioms Global366.Change.Extension.compare
#print axioms Global366.Change.Extension.advance
