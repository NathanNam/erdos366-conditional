import ChangeLayer
/-! Change of coefficients for finite ordered data on the two original lattices.
Every occurrence of a row at a slot reads one more layer. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

variable [DecidableEq ι] [Fintype ι]

namespace Rows
variable (B : Rows F ι m)
def cost : (ι → ℕ) → List ι → ℝ
  | _, [] => 0
  | k, i::L => B.discount i * sInf (B.values k i) + cost (inc k i) L

def squareSum (k : ι → ℕ) := ∑ i, B.discount i * (k i:ℝ)^2

theorem square_inc (k : ι → ℕ) (i : ι) :
    B.squareSum (inc k i) = B.squareSum k + 2 * B.discount i * ((k i:ℝ) + 1/2) := by
  rw [squareSum,squareSum,← sub_eq_iff_eq_add',← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp only [inc,ite_true,Nat.cast_add,Nat.cast_one]
    ring
  · intro j _ hj
    simp [inc,hj]
end Rows

namespace Extension
variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)

def cost : (ι → ℕ) → List ι → ℝ
  | _, [] => 0
  | k, i::L => B.discount i * (∑ g, sInf (C.values k i g)) + cost (Rows.inc k i) L

def Attained : (ι → ℕ) → List ι → Prop
  | _, [] => True
  | k, i::L => IsLeast (B.values k i) (sInf (B.values k i)) ∧
     (∀ g, IsLeast (C.values k i g) (sInf (C.values k i g))) ∧ Attained (Rows.inc k i) L

theorem walk {a : ι → ℕ} (hc : C.Compatible a) (hb : B.Independent)
    (k : ι → ℕ) (hk : (B.ker k).FG) (hs : C.Split k)
    (L : List ι) (hl : ∀ i, k i + L.count i = a i) :
    C.Attained k L ∧ C.Split a ∧
    C.cost k L = (e:ℝ)*B.cost k L + H.D/2 * (B.squareSum a - B.squareSum k) := by
  induction L generalizing k with
  | nil =>
    have he : k = a := funext fun i => by simpa using hl i
    subst k
    simp [Attained,cost,Rows.cost,hs]
  | cons i L ih =>
    have hi : k i < a i := by have := hl i; simp at this; omega
    have ht (j : ι) : Rows.inc k i j + L.count j = a j := by
      have hh := hl j
      by_cases hj : j=i <;> simp [Rows.inc,hj,Ne.symm] at hh ⊢
      all_goals omega
    obtain ⟨ha,he,hb'⟩ := C.layer hc hs hb hk hi
    obtain ⟨hu,hv,hw⟩ := ih _ (B.fg_next hk i) (C.advance hc hs hi) ht
    refine ⟨⟨ha,he,hu⟩,hv,?_⟩
    rw [cost,Rows.cost,hb',hw,B.square_inc]
    ring

theorem finite (hb : B.Independent) (a : ι → ℕ) (hc : C.Compatible a)
    (L : List ι) (hl : ∀ i, L.count i = a i) :
    C.Attained 0 L ∧ C.Split a ∧
    C.cost 0 L = (e:ℝ)*B.cost 0 L + H.D/2 * B.squareSum a := by
  have hg : (B.ker 0).FG := by rw [B.ker_zero]; exact Module.Finite.fg_top
  have h := C.walk hc hb 0 hg C.start L (fun i => by simpa using hl i)
  simpa only [show B.squareSum 0 = 0 by simp [Rows.squareSum],sub_zero] using h

theorem normalized (he : 0 < e) (hb : B.Independent) (a : ι → ℕ) (hc : C.Compatible a)
    (L : List ι) (hl : ∀ i, L.count i = a i) :
    C.cost 0 L / (e:ℝ) = B.cost 0 L + (H.D/e)/2 * B.squareSum a := by
  rw [(C.finite hb a hc L hl).2.2]
  have hp : (e:ℝ) ≠ 0 := by positivity
  field_simp

end Extension

end
end Global366.Change

#print axioms Global366.Change.Extension.finite
#print axioms Global366.Change.Extension.normalized
