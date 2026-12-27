import SmallRows
import ThreeCount
import TernaryChart93

/-! The ternary fibre. Count the unique unit root on each half in the
cases where the square root of B is a unit. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93 Profile366 Finset Pivot93
variable {ζ X t U : ℂ_[p]} {r m : ℝ} {a : ℤ}

def Quartet (ζ X : ℂ_[p]) (g : ℝ) :=
  ∀ T : Fin 4 → ℂ_[p], (∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i)) →
    ∃ v : Fin 4 → ℝ, (∀ i, ∀ U : ℂ_[p], U^3=T i → Row F ζ U (v i)) ∧ ∑ i, v i=g

theorem prices {b : ℝ} (hX : X^2=(a:ℂ_[p])+1)
    (h : ∀ F : Fontaine p, ∀ ζ : ℂ_[p], ζ^2+ζ+1=0 →
      ∃ g h, Quartet F ζ X g ∧ Quartet F ζ (-X) h ∧ g+h=8*b) : Average p a b := by
  intro F ζ hz
  obtain ⟨g,h,hg,hh,he⟩ := h F ζ hz
  obtain ⟨T,hT⟩ := splitQuartic X
  obtain ⟨S,hS⟩ := splitQuartic (-X)
  obtain ⟨U,V,hU,hV,hz'⟩ := cubes _ X T S hX hT hS
  obtain ⟨x,hx,hx'⟩ := hg T hT
  obtain ⟨y,hy,hy'⟩ := hh S hS
  refine ⟨U,V,fun i _ => x i,fun i _ => y i,hz',
    fun i k => hx i _ (hU i k),fun i k => hy i _ (hV i k),?_⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,hx',hy']
  push_cast
  linarith

theorem thirds {b : ℝ} (hp : p.val=3)
    (ht : ∀ t : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 →
      (VExact p.val t 0 ∨ VExact p.val t 1) ∧
      (∀ U : ℂ_[p], U^3=t → (VExact p.val t 0 → Row F ζ U b) ∧
        (¬VExact p.val t 0 → Row F ζ U (threeEnvelope (7/6))))) :
    Quartet F ζ X (b + 3*threeEnvelope (7/6)) := by
  intro T hT
  have hr := fun i => ht (T i) (Ternary.rootAt hT i)
  obtain ⟨k,hk,hu⟩ := Ternary.oneUnit hp hT (fun i => (hr i).1)
  let L := threeEnvelope (7/6)
  refine ⟨fun i => L + if i=k then b-L else 0,?_,?_⟩
  · intro i U hU
    dsimp only
    by_cases hi : i=k
    · subst i
      rw [ite_eq_left rfl,add_sub_cancel]
      exact ((hr k).2 U hU).1 hk
    · rw [ite_eq_right hi,add_zero]
      exact ((hr i).2 U hU).2 (fun h0 => hi (hu i h0))
  · simp [Finset.sum_add_distrib,L]
    ring

theorem envelope (hp : p.val = 3) (hz : ζ^2+ζ+1=0) (hτ : 0 ≤ r)
    (ht : VExact p.val t r) (hd : VBound p.val (F.D t) 0)
    (h : VExact p.val (t-1) 0) (hu : U^3=t) :
    Row F ζ U (threeEnvelope (1/2+2*r/3)) := by
  obtain ⟨f,_,he,hs,hd'⟩ := TernaryChart93.ordinary F hp hz hτ ht hd h hu
  exact firstThree F hp f he hs (by linarith) (hd'.mono (by linarith))

theorem threeDividesB (hp : p.val=3) (hr : 2 ≤ r)
    (hb : VExact p.val ((a+1:ℤ):ℂ_[p]) r) :
    Average p a (threeEnvelope 1) := by
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq ((a+1:ℤ):ℂ_[p]) (show 0<2 by decide)
  have hx : X^2=(a:ℂ_[p])+1 := by rw [hX]; push_cast; rfl
  have key (Y : ℂ_[p]) (hY : Y^2=((a+1:ℤ):ℂ_[p]))
      (F : Fontaine p) (ζ : ℂ_[p]) (hζ : ζ^2+ζ+1=0) (t U : ℂ_[p])
      (ht : t^4-8*Y*t^3+18*t^2-27=0) (hu : U^3=t) : Row F ζ U (threeEnvelope 1) := by
    obtain ⟨v,d,h⟩ := threeB F hp hr hb hY ht
    have z := envelope F hp hζ (by norm_num) v d h hu
    rwa [show (1:ℝ)/2+2*(3/4)/3=1 by norm_num] at z
  simpa only [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using
    uniform hx (key X hX) (key (-X) (by rw [neg_sq,hX]))

theorem threeNeither (hp : p.val=3) (ha : VExact p.val (a:ℂ_[p]) 0)
    (hb : VExact p.val ((a+1:ℤ):ℂ_[p]) 0) :
    Average p a ((threeEnvelope (1/2) + 3*threeEnvelope (7/6))/4) := by
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq ((a+1:ℤ):ℂ_[p]) (show 0<2 by decide)
  have hx : X^2=(a:ℂ_[p])+1 := by rw [hX]; push_cast; rfl
  apply prices hx
  intro F ζ hζ
  have key (Y : ℂ_[p]) (hY : Y^2=((a+1:ℤ):ℂ_[p])) :
      Quartet F ζ Y (threeEnvelope (1/2) + 3*threeEnvelope (7/6)) := by
    apply thirds F hp
    intro t ht
    have ha' : VExact p.val (Y^2-1) 0 := by rw [hY,← hX,hx,add_sub_cancel_right]; exact ha
    obtain ⟨v,d,h⟩ := threeBoth F hp ha' hb hY ht
    refine ⟨v,fun U hu => ⟨fun hv => ?_,fun hn => ?_⟩⟩
    · simpa using envelope F hp hζ le_rfl hv d h hu
    · have z := envelope F hp hζ (by norm_num) (v.resolve_left hn) d h hu
      rwa [show (1:ℝ)/2+2*1/3=7/6 by norm_num] at z
  exact ⟨_,_,key X hX,key (-X) (by rw [neg_sq,hX]),by ring⟩

end
end Read366
#print axioms Read366.thirds
#print axioms Read366.threeDividesB
#print axioms Read366.threeNeither
