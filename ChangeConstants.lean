import ChangeDenominator
import ChangeEntry
import ChangeOrders

/-! Construct coefficients over the second factor. Each embedding
sees the prescribed matrix, regardless of the denominators chosen
over the base ring. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open NumberField Polynomial
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
variable (σ : Fin e ≃ Fontaine.Branch p K) (s : Fin 8 → ℂ_[p]) (Q : Fin 8 → Quad ℚ[X])

structure Constants where
  t : Fin 8 → Fin e → ℕ
  A : Fin 8 → Fin e → Quad (𝓞 K)
  spec : ∀ i g, Match (σ g) (s i) (Q i) (t i g) (A i g)

def DefinedOver (K : Type) [Field K] (s : Fin 8 → ℂ_[p]) : Prop :=
  ∀ i, ∃ τ : Fontaine.Branch p K, ∃ y : K, τ y = s i

theorem constants_exist (hs : DefinedOver K s) : Nonempty (Constants K σ s Q) := by
  choose t A h using fun i g => match_exists K (σ g) (s i) (hs i) (Q i)
  exact ⟨⟨t,A,h⟩⟩

variable {K σ s Q}
namespace Constants
variable (F : Fontaine p) (R : Constants K σ s Q)

def Y (i : Fin 8) (g : Fin e) : Quad (actual F K).R :=
  ⟨(actual F K).of (R.A i g).a,(actual F K).of (R.A i g).b,
   (actual F K).of (R.A i g).c,(actual F K).of (R.A i g).d⟩

def D (i : Fin 8) (g : Fin e) : (actual F K).R := (R.t i g : (actual F K).R)

theorem den_ne (i : Fin 8) (g : Fin e) :
    ((numberFrame F K σ).branch i.val g).θ (R.D F i g) ≠ 0 := by
  rw [D,map_natCast]
  exact_mod_cast (R.spec i g).pos.ne'

variable {F} {d : ℕ}
theorem agrees (X : Model F s Q d) :
    BranchRows (numberFrame F K σ) X (R.Y F) (R.D F) := by
  intro i g
  have hz := (X.correct i).preserves
  have hv := (X.correct i).nonzero
  obtain ⟨ha,hb,hc,hd⟩ := (X.correct i).cleared
  have hm := R.spec i g
  exact ⟨number_entry F K σ i.val d g hz _ hv ha _ _ hm.a,
    number_entry F K σ i.val d g hz _ hv hb _ _ hm.b,
    number_entry F K σ i.val d g hz _ hv hc _ _ hm.c,
    number_entry F K σ i.val d g hz _ hv hd _ _ hm.d⟩

variable {q : ℚ} {U : F.A}
def extRows (X : Model F s Q d) (hU : RationalShift F q U) (n : ℕ) :=
  modelExtension (numberFrame F K σ) X hU n (R.Y F) (R.D F) (R.den_ne F)

theorem comparison (X : Model F s Q d) (hU : RationalShift F q U)
    {n : ℕ} (he : Even n) (hd : 3*n ≤ d) {u : ℝ} (hu : 1 ≤ u)
    (L : List (Fin 8 × Fin (n+1))) (hL : ∀ r, L.count r = profile p u n r) :
    (R.extRows X hU n).Attained 0 L ∧ (R.extRows X hU n).Split (profile p u n) ∧
    (R.extRows X hU n).cost 0 L = (e:ℝ)*(modelRows X hU n).cost 0 L +
      ord p (discr K : ℂ_[p])/2 * squares p u n := by
  have h := modelExtension_finite (numberFrame F K σ) X hU n (R.Y F) (R.D F)
    (R.den_ne F) (R.agrees X) _ (fun r => (depth p hu he r).trans hd) L hL
  rw [model_squares X hU he hu] at h
  exact h
end Constants

end
end Global366.Change

#print axioms Global366.Change.constants_exist
#print axioms Global366.Change.Constants.agrees
#print axioms Global366.Change.Constants.comparison
