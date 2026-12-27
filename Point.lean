import OtherOrder
import Average

/-! Fixed metric, fixed frequency profile, one mark. The quantities in
the inequality are defined on the Witt model, with the normalized
absolute values of the actual finite places of the field. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}


/-- The line is the first row of an integral determinant-one basis.
w is the source weight divided by log p. The alternate order is
permitted only at zero weight at the two ramified frequency patterns. -/
structure Test (p : Nat.Primes) where
  f : Flag
  s : ℂ_[p]
  w : ℝ
  middle : Bool

def Fits (t : Test p) (x y : ℂ_[p]) : Prop :=
  (∃ A, Chart p x y t.f t.s A) ∧ 0 ≤ t.w ∧
    (t.middle=true → t.w=0 ∧ (p.val=2 ∨ p.val=3))

/-- Integrated simultaneous pivot, divided by log p. -/
def D (t : Test p) : ℝ :=
  if t.middle then back (prism p) t.s else direct (prism p) t.s t.w

def flagHeight (f : Flag) := Real.log (Real.sqrt f.normSq)
def net (t : Test p) := (D t - t.w*flagHeight t.f) * Real.log p.val

abbrev Family (E : Type) [Field E] [NumberField E] :=
  (p : Nat.Primes) → PPlace E p.val → Test p

def admissible (S : Finset Nat.Primes) (x y : E) (T : Family E) :=
  ∀ p ∈ S, ∀ v : PPlace E p.val, Fits (T p v) (atPlace p v x) (atPlace p v y)

def gain (S : Finset Nat.Primes) (T : Family E) : ℝ :=
  ∑ p ∈ S, ∑ v : PPlace E p.val, v.place.weight * net (T p v)

def logSize (p : Nat.Primes) (v : PPlace E p.val) (x y : E) : ℝ :=
  Real.log (max (v.val.abv x) (v.val.abv y))

def finiteHeight (S : Finset Nat.Primes) (x y : E) : ℝ :=
  ∑ p ∈ S, ∑ v : PPlace E p.val, v.place.weight * logSize p v x y

def height (S : Finset Nat.Primes) (x y : E) := archMean x y + finiteHeight S x y

/-- Spectral input. Only a single nonreal algebraic point, the fixed
determinant-one hexagonal metric, the 1,2,1 profile and the positive
reflection upper bound. Off S we demand a zero-weight integral chart
and discard its gain. The full scalar contact is retained even off S.
All input flags and weights are universally quantified. -/
def PointInequality : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (e : E →ₐ[ℚ] ℂ)
    (x y : E), Nonreal e x y → ∀ S : Finset Nat.Primes, Off S x y →
    ∀ T : Family E, admissible S x y T →
    gain S T - Profile366.contact/2 ≤
      mass * height S x y + (Spectral93.C+Spectral93.Dplus)/2

theorem unit_size (S : Finset Nat.Primes) {x y : E} (h : Off S x y)
    (p : Nat.Primes) (hp : p ∉ S) (v : PPlace E p.val) : logSize p v x y = 0 := by
  obtain ⟨_,_,A,hc,he,_⟩ := h p hp v
  unfold logSize
  rw [← norm_atPlace,← norm_atPlace,chart_content hc,he,neg_zero,Real.rpow_zero,Real.log_one]

theorem free_gain {x y : ℂ_[p]} (h : Free p x y)
    (hc : ∀ s, VBound p.val s 0 → Cells (prism p) s) :
    ∃ t : Test p, Fits t x y ∧ t.w=0 ∧ 0 ≤ net t := by
  obtain ⟨f,s,A,hc',_,hd⟩ := h
  have hs := hc'.2.1
  refine ⟨⟨f,s,0,false⟩,⟨⟨A,hc'⟩,le_rfl,by simp⟩,rfl,?_⟩
  have hi := direct_lower (prism p) (hc s hs) le_rfl (usual (prism p) le_rfl hs hd)
    (show Extra (prism p) s (G 0) (H 0 0) 0 0 from Or.inl rfl)
  simp [bands,G,H] at hi
  simpa [net,D] using mul_nonneg hi (Real.log_natCast_nonneg p.val)

theorem pick_price {x y : ℂ_[p]} {b : ℝ} (hl : Local p x y b)
    (hc : ∀ s, VBound p.val s 0 → Cells (prism p) s) :
    ∃ t : Test p, Fits t x y ∧
      mass/2*b*Real.log p.val + mass*Real.log (max ‖x‖ ‖y‖) ≤ net t := by
  obtain ⟨f,s,A,d,ch,hd,h⟩ := hl
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have scale (t : Test p)
      (hh : mass/2*(b-2*d) ≤ D t - t.w * flagHeight t.f) :
      mass/2*b*Real.log p.val + mass*Real.log (max ‖x‖ ‖y‖) ≤ net t := by
    rw [chart_content ch,hd,Real.log_rpow hp]
    unfold net
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg p.val))
  rcases h with ⟨g,k,w,t,hw,hi,he,hb⟩|⟨hp',hb⟩|⟨hp',hb⟩
  · refine ⟨⟨f,s,w,false⟩,⟨⟨A,ch⟩,hw,by simp⟩,scale _ ?_⟩
    have h := direct_lower (prism p) (hc s ch.2.1) hw hi he
    change mass/2*(b-2*d) ≤ direct (prism p) s w - w * flagHeight f
    rw [flagHeight,f.height]
    unfold mass
    unfold total at hb
    unfold bands at h
    linarith only [h,hb]
  · refine ⟨⟨f,s,0,true⟩,⟨⟨A,ch⟩,le_rfl,fun _ => ⟨rfl,Or.inl hp'⟩⟩,scale _ ?_⟩
    simpa [D] using back_two (prism p) s hp' hb
  · refine ⟨⟨f,s,0,true⟩,⟨⟨A,ch⟩,le_rfl,fun _ => ⟨rfl,Or.inr hp'⟩⟩,scale _ ?_⟩
    simpa [D] using back_three (prism p) s hp' hb

end
end Global366
#print Global366.PointInequality
#print axioms Global366.unit_size
#print axioms Global366.free_gain
#print axioms Global366.pick_price
