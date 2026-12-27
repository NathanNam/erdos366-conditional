import Comparison
import FontaineBinaryChart93

/-! Quantified comparisons for the two small residue characteristics. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93 Profile366 Finset
variable {m r : ℝ} {a b : ℤ} {ζ ε X : ℂ_[p]}

/-- If every cube root over each half has the indicated uniform lower
bound, the full score is at least their mean. -/
theorem uniform {g h : ℝ} (hX : X^2=(a:ℂ_[p])+1)
    (q : ∀ F : Fontaine p, ∀ ζ : ℂ_[p], ζ^2+ζ+1=0 →
      ∀ t U : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → U^3=t → Row F ζ U g)
    (q' : ∀ F : Fontaine p, ∀ ζ : ℂ_[p], ζ^2+ζ+1=0 →
      ∀ t U : ℂ_[p], t^4-8*(-X)*t^3+18*t^2-27=0 → U^3=t → Row F ζ U h) :
    Average p a ((g+h)/2) := by
  intro F ζ hζ
  obtain ⟨T,hT⟩ := splitQuartic X
  obtain ⟨S,hS⟩ := splitQuartic (-X)
  obtain ⟨U,V,hU,hV,hz⟩ := cubes _ X T S hX hT hS
  refine ⟨U,V,fun _ _ => g,fun _ _ => h,hz,?_,?_,?_⟩
  · intro i k
    exact q F ζ hζ (T i) _ (by rw [hT]; exact Finset.prod_eq_zero (mem_univ i) (sub_self _)) (hU i k)
  · intro i k
    exact q' F ζ hζ (S i) _ (by rw [hS]; exact Finset.prod_eq_zero (mem_univ i) (sub_self _)) (hV i k)
  · norm_num
    linarith

theorem evenB (hp : p.val=2) (hr : 2 ≤ r)
    (hb : VExact p.val ((a+1:ℤ):ℂ_[p]) r) :
    Average p a (-3/32) := by
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq ((a+1:ℤ):ℂ_[p]) (show 0<2 by decide)
  have hx : X^2=(a:ℂ_[p])+1 := by rw [hX]; push_cast; rfl
  have key (Y : ℂ_[p]) (hY : Y^2=((a+1:ℤ):ℂ_[p]))
      (F : Fontaine p) (ζ : ℂ_[p]) (hζ : ζ^2+ζ+1=0) (t U : ℂ_[p])
      (ht : t^4-8*Y*t^3+18*t^2-27=0) (hu : U^3=t) : Row F ζ U (-3/32) := by
    have h := Binary.evenFamily F hp hr hb hY hζ (show (1:ℂ_[p])^2=1 by simp) ht hu
    obtain ⟨_,_,_,f,_,_,he,hs,hd⟩ := h.2.2.2.2
    refine ⟨f,0,he,hs.bound.mono (by norm_num),Or.inr (Or.inl ⟨hp,?_⟩)⟩
    rw [mul_zero,sub_zero]
    exact fun _ _ _ => binary0 F hp hs.bound hd
  rw [show (-3:ℝ)/32=(-3/32 + -3/32)/2 by norm_num]
  exact uniform hx (key X hX) (key (-X) (by rw [neg_sq,hX]))

theorem even_of_zero (hp : p.val=2) (ha : VExact p.val (a:ℂ_[p]) 0)
    (hb : VExact p.val ((a+1:ℤ):ℂ_[p]) r) (hr : r=0 ∨ 2≤r) : 2≤r := by
  have notEven {k : ℤ} (h : VExact p.val (k:ℂ_[p]) 0) : ¬(2:ℤ) ∣ k := by
    rintro ⟨l,rfl⟩
    have hi : VBound p.val (l:ℂ_[p]) 0 := by
      rcases l with l|l
      · simpa using VBound.natCast (p:=p.val) (K:=ℂ_[p]) l
      · simpa [Int.negSucc_eq] using (VBound.natCast (p:=p.val) (K:=ℂ_[p]) (l+1)).neg
    rw [Int.cast_mul,Int.cast_ofNat] at h
    have hv := h.bound_iff.mp ((Binary.two hp).bound.mul hi)
    norm_num at hv
  rcases hr with rfl|h
  · have h1 := notEven ha
    have h2 := notEven hb
    omega
  · exact h

def PositiveTwo : Prop :=
  ∀ (p : Nat.Primes), p.val=2 → ∀ (a : ℤ) (m : ℕ), 3≤m →
    VExact p.val (a:ℂ_[p]) m → ∀ w h, Average p a (binary m w h)

theorem reduceTwo (pos : PositiveTwo) : AtTwo := by
  intro q hp a m r hm hr ha hb w h
  rcases hm with rfl|h3
  · rw [Nat.cast_zero] at ha
    have hv := even_of_zero hp ha hb (by exact_mod_cast hr)
    rw [binary,ite_eq_left rfl,Pivot93.zero_rows.1]
    exact evenB hp hv hb
  · exact pos q hp a m h3 ha w h

theorem firstThree {U : ℂ_[p]} (hp : p.val = 3)
    (f : Flag) (he : VExact p.val (f.first ζ U) 0)
    (hs : VBound p.val (f.chart ζ U) (1/2))
    (hm : 0 ≤ m) (hd : VBound p.val (F.D (f.chart ζ U)) (-m)) :
    Row F ζ U (Pivot93.threeEnvelope m) := by
  refine ⟨f,0,he,hs.mono (by norm_num),Or.inr (Or.inr ⟨hp,?_⟩)⟩
  rw [mul_zero,sub_zero]
  exact fun _ _ _ => atThree F hp hs hm hd

end
end Read366
#print axioms Read366.evenB
#print axioms Read366.reduceTwo
#print axioms Read366.firstThree
