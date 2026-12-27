import LocalPrice
import Fibres
import FontaineGood93

/-! The entire regular contribution for every p>3, with both signs
and all 24 rows. Roots are counted with multiplicity. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93 Profile366 Finset
variable {m r : ℝ} {a b : ℤ} {ζ ε X : ℂ_[p]}

/-- Local evidence on all roots at p. No multiplicity or prime cases
are built into this definition. Requiring it for every Fontaine model
includes the Witt model used to prove nonempty_fontaine. -/
def Average (p : Nat.Primes) (a : ℤ) (B : ℝ) : Prop :=
  ∀ F : Fontaine p, ∀ ζ : ℂ_[p], ζ^2+ζ+1=0 →
    ∃ (U V : Fin 4 → Fin 3 → ℂ_[p]) (g h : Fin 4 → Fin 3 → ℝ),
      (∀ z, FullPoly (a:ℂ_[p]) z =
        (∏ i, ∏ k, (z-U i k)) * (∏ i, ∏ k, (z-V i k))) ∧
      (∀ i k, Row F ζ (U i k) (g i k)) ∧
      (∀ i k, Row F ζ (V i k) (h i k)) ∧
      24*B ≤ (∑ i, ∑ k, g i k) + (∑ i, ∑ k, h i k)

open scoped Classical in
def part (ε : ℂ_[p]) (m : ℝ) (w : Pair) :=
  if ε = 1 then integrated m (m-1) |w.1| (4/3) else integrated m (m-1) |w.2| 12

theorem closeRow {U : ℂ_[p]} (hm : 0 ≤ m) (w : Pair) (h : CloseChart F ε ζ U m) :
    Row F ζ U (part ε m w) := by
  obtain ⟨ω,_,_,f,_,hf,hv,hs,hd⟩ := h
  refine ⟨f,0,hv,hs.bound.mono hm,?_⟩
  rw [mul_zero,sub_zero]
  rcases hf with ⟨e,hf⟩|⟨e,hf⟩
  · rw [part,ite_eq_left e,hf]
    norm_num
    exact ordinary F hm hs.bound hd (abs_nonneg _)
  · have hh : ε ≠ 1 := by rw [e]; norm_num
    rw [part,ite_eq_right hh,hf]
    norm_num
    exact ordinary F hm hs.bound hd (abs_nonneg _)

theorem tetrad (hp : 3 < p.val) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1)
    (hz : ζ^2+ζ+1=0) (w : Pair) :
    ∃ (ε : ℂ_[p]) (T : Fin 4 → ℂ_[p]) (g : Fin 4 → ℝ), ε^2=1 ∧
      VExact p.val (X+ε) m ∧ (∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i)) ∧
      (∀ i, ∀ U : ℂ_[p], U^3=T i → Row F ζ U (g i)) ∧
      ∑ i, g i = part ε m w := by
  obtain ⟨ε,T,he,hx,hT,_,⟨i,hi,_⟩,hu⟩ := largeFamily F hp hm ha hX hz
  refine ⟨ε,T,fun j => if j=i then part ε m w else 0,he,hx,hT,?_,by simp⟩
  intro j U hU
  dsimp only
  split
  · next e =>
      subst j
      exact closeRow F (by linarith) w ((hu i U hU).1 hi)
  · exact zeroScore F (hu j U hU).2

theorem paired {ε' : ℂ_[p]} (hp : 3 < p.val) (hm : 3 ≤ m)
    (he : ε^2=1) (he' : ε'^2=1) (h : VExact p.val (X+ε) m)
    (h' : VExact p.val (-X+ε') m) (w : Pair) :
    part ε m w + part ε' m w = both m (m-1) w := by
  have e : ε ≠ ε' := by
    intro eq
    subst ε'
    have ha := h.bound.add h'.bound
    rw [show X+ε+(-X+ε)=2*ε by ring] at ha
    have h0 := ((unit2 hp).mul (unitSign he)).bound_iff.mp ha
    linarith
  rcases sq_eq_one_iff.mp he with e1|e1 <;>
    rcases sq_eq_one_iff.mp he' with e2|e2 <;> rw [e1,e2] at e ⊢
  · exact (e rfl).elim
  · simp [both,part,Ne.symm e]
  · simp [both,part,e,add_comm]
  · exact (e rfl).elim

theorem large (hp : 3 < p.val) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (w : Pair) :
    Average p a (both m (m-1) w / 8) := by
  intro F ζ hz
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ_[p])+1) (show 0<2 by decide)
  obtain ⟨ε,T,g,he,hx,hT,hg,hg'⟩ := tetrad F hp hm ha hX hz w
  have hX' : (-X)^2=(a:ℂ_[p])+1 := by rw [neg_sq,hX]
  obtain ⟨ε',S,h,he',hx',hS,hh,hh'⟩ := tetrad F hp hm ha hX' hz w
  obtain ⟨U,V,hU,hV,hz'⟩ := cubes _ X T S hX hT hS
  refine ⟨U,V,fun i _ => g i,fun i _ => h i,hz',
    fun i k => hg i _ (hU i k),fun i k => hh i _ (hV i k),?_⟩
  have hs := paired hp hm he he' hx hx' w
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hg',hh']
  push_cast
  linarith

theorem good (hp : 3 < p.val) (hr : r=0 ∨ 2 ≤ r)
    (ha : VExact p.val (a:ℂ_[p]) 0) (hb : VExact p.val (b:ℂ_[p]) r)
    (hab : b=a+1) : Average p a 0 := by
  intro F ζ hz
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq (b:ℂ_[p]) (show 0<2 by decide)
  have hx : X^2=(a:ℂ_[p])+1 := by rw [hX,hab]; push_cast; rfl
  obtain ⟨T,hT⟩ := splitQuartic X
  obtain ⟨S,hS⟩ := splitQuartic (-X)
  obtain ⟨U,V,hU,hV,hz'⟩ := cubes _ X T S hx hT hS
  have key (Y : ℂ_[p]) (hY : Y^2=(b:ℂ_[p])) (R : Fin 4 → ℂ_[p])
      (hR : ∀ z, z^4-8*Y*z^3+18*z^2-27=∏ i, (z-R i))
      (i : Fin 4) (z : ℂ_[p]) (h : z^3=R i) : Row F ζ z 0 := by
    have h0 : VExact p.val (Y^2-1) 0 := by rw [hY,← hX,hx,add_sub_cancel_right]; exact ha
    have hj := goodFamily F hp hr h0 hb hY hz (R i) z (by
      rw [hR]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) h
    exact zeroScore F hj.2.2.2.2
  exact ⟨U,V,fun _ _ => 0,fun _ _ => 0,hz',
    fun i k => key X hX T hT i _ (hU i k),
    fun i k => key (-X) (by rw [neg_sq,hX]) S hS i _ (hV i k),by simp⟩

end
end Read366
#print axioms Read366.large
#print axioms Read366.good
