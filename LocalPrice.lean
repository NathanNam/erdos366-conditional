import Sharp
import Words
import FontaineFamily93

/-! Local tests at a single constant mark. All valuations are in units
v(p)=1. Inequalities are on actual readings, never a chosen table of
multiplicities. A test may discard some of the available gain. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93

/-- Continuous lower functions for the two isolated orders.
An arbitrary column and a possibly different column in the first kernel. -/
def Isolated (s : ℂ_[p]) (g h : ℝ → ℝ) : Prop :=
  Continuous g ∧ Continuous h ∧
  ∀ (j : ℕ) (x : ℝ) (U : F.A), U ∈ F.T → VExact p.val (F.atShift j U) (x/2) →
  ∀ X a, Represents F j U s X a → VBound p.val (fst a) (g x) ∧
    ∀ Y b, Represents F j U s Y b → fst b = 0 → VBound p.val (fst a * (-snd b)) (h x)

/-- Extra simultaneous gain at the next slot, after the slot at base
frequency vanishes. The restrictions allow both orders at the next slot. -/
def Extra (s : ℂ_[p]) (g h : ℝ → ℝ) (w t : ℝ) : Prop :=
  t=0 ∨ (p.val = 2 ∧ 0 ≤ t ∧
    ∀ (u : ℝ), 1 ≤ u → u ≤ 2 → ∀ U : F.A, U ∈ F.T →
      VExact p.val (F.atShift 0 U) (w*u/2) → ∀ X a,
        first F 0 (U^2) s X=0 → Represents F 1 U s X a →
        VBound p.val (fst a) (g (2*(w*u))+t) ∧
        ∀ Y b, Represents F 1 U s Y b → fst b=0 →
          VBound p.val (fst a * (-snd b)) (h (2*(w*u))+t))

def total (g h : ℝ → ℝ) (w f : ℝ) :=
  2/(4/3)*((∫ r in (1/5:ℝ)..4/15, g (w/r))
    + (∫ r in (4/15:ℝ)..4/5, h (w/r))
    + (∫ r in (4/5:ℝ)..1, g (w/r)) - w*Real.log f/4)

/-- f is the fourth power of the norm of the primitive flag.
For the zero-weight alternatives, test every possible list of nonzero
outputs at each of the base-frequency intervals. -/
def Tests (s : ℂ_[p]) (f b : ℝ) : Prop :=
  (∃ g h w t, 0 ≤ w ∧ Isolated F s g h ∧ Extra F s g h w t ∧
     b ≤ total g h w f + 3/8*t) ∨
  (p.val = 2 ∧ ∀ u v t, A22 F s u → A21 F s v → A121 F s t → b ≤ binarySum u v t) ∨
  (p.val = 3 ∧ ∀ u v t, A2 F s u → A21 F s v → A12 F s t → b ≤ ternarySum u v t)

/-- A chart whose second coefficient divided by its first is integral.
Twice the finite content e is moved to the local side. -/
def Row (ζ U : ℂ_[p]) (b : ℝ) : Prop :=
  ∃ (f : Flag) (e : ℝ), VExact p.val (f.first ζ U) e ∧ VBound p.val (f.chart ζ U) 0 ∧
    Tests F (f.chart ζ U) ((4/3) * (f.form : ℝ)^2) (b-2*e)

def G (c x : ℝ) := min (x/2) (c-x/2)
def H (c d x : ℝ) := min x (min d (2*c-x))

theorem usual (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d) :
    Isolated F s (G c) (H c d) := by
  refine ⟨by unfold G; fun_prop, by unfold H; fun_prop,?_⟩
  intro j x U ht hu X a ha
  have hU : VExact p.val (F.atShift j U) (x/1/2) := by simpa
  refine ⟨?_,fun Y b hb hk => ?_⟩
  · simpa [layerOne,G] using one F j hU hs ha
  · simpa [layerTwo,H] using two F j ht hU hc hs hd ha hb hk

theorem ordinary {w f : ℝ} (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : VBound p.val (F.D s) d) (hw : 0 ≤ w) :
    Tests F s f (integrated c d w f) :=
  Or.inl ⟨_,_,w,0,hw,usual F hc hs hd,Or.inl rfl,by rw [mul_zero,add_zero]; exact le_rfl⟩

theorem zeroScore {ζ U : ℂ_[p]}
    (ch : ∃ f : Flag, f.form=1 ∧ VExact p.val (f.first ζ U) 0 ∧ Integral F (f.chart ζ U)) :
    Row F ζ U 0 := by
  obtain ⟨f,_,he,hv,hd⟩ := ch
  refine ⟨f,0,he,hv,?_⟩
  simpa [integrated,layerOne,layerTwo] using
    (ordinary F (f:=(4/3) * (f.form : ℝ)^2) le_rfl hv hd (le_refl 0))

theorem extraFive {w : ℝ} (hp : p.val = 2) (hs : VBound p.val s (7/4))
    (hd : VBound p.val (F.D s) (1/2)) (hw : 0 ≤ w) :
    Extra F s (G (7/4)) (H (7/4) (1/2)) w (max 0 (min 1 (7/4-4*w))) := by
  by_cases h : 7/4 ≤ 4*w
  · left
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine Or.inr ⟨hp,le_max_left _ _,?_⟩
  intro u _ hu U ht hr X a hk ha
  have hm : 2*(w*u) ≤ 7/4 := by nlinarith
  have hU : VExact p.val (F.atShift 1 U) (w*u) := by
    have h2 := F.atShift_add_T 0 1 ht
    rw [pow_one,congrArg (fun n : ℕ => F.atShift 0 U ^ n) hp,sq] at h2
    rw [show (1:ℕ) = 0+1 by rfl,h2]
    simpa only [add_halves] using hr.mul hr
  constructor
  · have hi := bonusFirst F 0 hp ht hr hs hw hu hm hk
    unfold first at hi
    unfold Represents at ha
    change VBound p.val (fst (value F 1 _ _ _)) _ at hi
    rw [← ha, fst_mul, F.fst_dual, ← Fontaine.atShift_apply] at hi
    apply hU.cancel_left
    apply hi.mono
    unfold G
    linarith [min_le_left (2*(w*u)/2) (7/4-2*(w*u)/2)]
  · intro Y b hb h0
    have hi := bonusBoth F 0 hp ht hr hs hd hw hu hm hk ha hb h0
    apply hi.mono
    exact add_le_add_left (min_le_min le_rfl (min_le_left ..)) _

theorem five {w f : ℝ} (hp : p.val = 2) (hs : VBound p.val s (7/4))
    (hd : VBound p.val (F.D s) (1/2)) :
    Tests F s f (integrated (7/4) (1/2) |w| f + Profile366.bonus w) := by
  refine Or.inl ⟨_,_,|w|,_,abs_nonneg _,usual F (by norm_num) hs hd,
    extraFive F hp hs hd (abs_nonneg _),?_⟩
  unfold Profile366.bonus
  exact le_rfl

end
end Read366
#print axioms Read366.ordinary
#print axioms Read366.zeroScore
#print axioms Read366.five
