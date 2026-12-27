import TwoComplete
import ThreeComplete
import ComplexFamily

/-! A comparison for arbitrary finite polynomial root families in the
fixed hexagonal metric, with reciprocal orders 1,2,1. This is a proposed
specialization, not a proof of the general spectral preprint. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Fontaine93 Profile366 Finset Polynomial
variable {ι : Type} [Fintype ι] {a b : ℕ}

def evalInt {K : Type*} [Field K] (z : K) (P : ℤ[X]) : K := aeval z P

def Inside (ι : Type) [Fintype ι] (P : ℤ[X]) (p : Nat.Primes) (g : ℝ) : Prop :=
  ∀ F : Fontaine p, ∀ ζ : ℂ_[p], ζ^2+ζ+1=0 →
    ∃ (R : ι → ℂ_[p]) (v : ι → ℝ),
      (∀ z, evalInt z P = ∏ i, (z-R i)) ∧ (∀ i, Row F ζ (R i) (v i)) ∧
      (Fintype.card ι : ℝ)*g ≤ ∑ i, v i

/-- Explicit zero-weight witnesses off the finite support. -/
def Outside (ι : Type) [Fintype ι] (P : ℤ[X]) (p : Nat.Primes) : Prop :=
  ∀ F : Fontaine p, ∀ ζ : ℂ_[p], ζ^2+ζ+1=0 →
    ∃ R : ι → ℂ_[p], (∀ z, evalInt z P = ∏ i, (z-R i)) ∧
      ∀ i, ∃ f : Flag, VExact p.val (f.first ζ (R i)) 0 ∧ Integral F (f.chart ζ (R i))

/-- Global input only. There is no adjacency, power condition,
exceptional prime table, size threshold or search in this statement.
The root enumerations may differ from place to place. -/
def Absolute : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (P : ℤ[X]) (R : ι → ℂ),
  (∀ z, evalInt z P = ∏ i, (z-R i)) →
  ∀ ζ : ℂ, ζ.re= -1/2 → ζ.im^2=3/4 → (∀ i, notReal ζ (R i)) →
  ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) → ∀ g : ℕ → ℝ,
    (∀ p : Nat.Primes, p.val ∈ S → Inside ι P p (g p.val)) →
    (∀ p : Nat.Primes, p.val ∉ S → Outside ι P p) →
    mass/2 * (∑ q ∈ S, g q * Real.log q) - Profile366.contact/2 ≤
      mass/2 * ((∑ i, Real.log (archSq ζ (R i))) / (Fintype.card ι : ℝ)) +
        (Spectral93.C + Spectral93.Dplus)/2

def coverPoly (a : ℤ) : ℤ[X] :=
  (Polynomial.X^6-1)*(Polynomial.X^6-9)^3 - 64*C a*Polynomial.X^18

theorem evalCover {K : Type*} [Field K] (A : ℤ) (z : K) :
    evalInt z (coverPoly A) = FullPoly (A:K) z := by
  simp [evalInt,coverPoly,FullPoly,map_ofNat]

def join {K : Type*} (U V : Fin 4 → Fin 3 → K) : Idx → K
  | (false,i,k) => U i k
  | (true,i,k) => V i k

theorem cardIdx : Fintype.card Idx = 24 := by simp [Idx]

theorem productJoin {K : Type*} [Field K] (A : ℤ) (U V : Fin 4 → Fin 3 → K)
    (h : ∀ z, FullPoly (A:K) z = (∏ i, ∏ k, (z-U i k)) * (∏ i, ∏ k, (z-V i k))) (z : K) :
    evalInt z (coverPoly A) = ∏ i, (z-join U V i) := by
  rw [evalCover,h]
  simp only [Idx,Fintype.prod_prod_type,Fintype.prod_bool,join]
  ring

theorem inside {A : ℤ} {g : ℝ} (h : Average p A g) :
    Inside Idx (coverPoly A) p g := by
  intro F ζ hz
  obtain ⟨U,V,x,y,hP,hu,hv,hs⟩ := h F ζ hz
  refine ⟨join U V,join x y,productJoin A U V hP,?_,?_⟩
  · rintro ⟨_|_,i,k⟩
    · exact hu i k
    · exact hv i k
  · rw [cardIdx]
    simp only [Idx,Fintype.sum_prod_type,Fintype.sum_bool,join]
    push_cast
    linarith

theorem unweighted {A B : ℤ} (hp : 3<p.val) (ha : VExact p.val (A:ℂ_[p]) 0)
    (hb : VExact p.val (B:ℂ_[p]) 0) (e : B=A+1) :
    Outside Idx (coverPoly A) p := by
  intro F ζ hz
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ_[p]) (show 0<2 by decide)
  have hx : X^2=(A:ℂ_[p])+1 := by rw [hX,e]; push_cast; rfl
  obtain ⟨T,hT⟩ := splitQuartic X
  obtain ⟨S,hS⟩ := splitQuartic (-X)
  obtain ⟨U,V,hU,hV,hz'⟩ := cubes _ X T S hx hT hS
  have key (Y : ℂ_[p]) (hY : Y^2=(B:ℂ_[p])) (R : Fin 4 → ℂ_[p])
      (hR : ∀ z, z^4-8*Y*z^3+18*z^2-27=∏ i, (z-R i))
      (i : Fin 4) (z : ℂ_[p]) (h : z^3=R i) :
      ∃ f : Flag, VExact p.val (f.first ζ z) 0 ∧ Integral F (f.chart ζ z) := by
    have h0 : VExact p.val (Y^2-1) 0 := by rw [hY,← hX,hx,add_sub_cancel_right]; exact ha
    obtain ⟨f,_,hv,hd⟩ := (goodFamily F hp (Or.inl rfl) h0 hb hY hz (R i) z
      (Ternary.rootAt hR i) h).2.2.2.2
    exact ⟨f,hv,hd⟩
  refine ⟨join U V,productJoin A U V hz',?_⟩
  rintro ⟨_|_,i,k⟩
  · exact key X hX T hT i _ (hU i k)
  · exact key (-X) (by rw [neg_sq,hX]) S hS i _ (hV i k)

theorem specialize (spectral : Absolute) : Comparison := by
  intro a b ha adj ζ hr hi hn S hS hp g hg
  have hA : Profile366.signed a b = 64*((orient a b : ℤ):ℂ) := by
    unfold Profile366.signed orient
    split <;> simp
  obtain ⟨R,hR,hN,hH⟩ := complexFamily a b _ hA ζ hn
  have he (z : ℂ) : evalInt z (coverPoly (orient a b)) = ∏ i, (z-R i) := by rw [evalCover,hR]
  have him (p : Nat.Primes) (h : p.val ∈ S) : Inside Idx (coverPoly (orient a b)) p (g p.val) := by
    have hv := hg p
    rw [ite_eq_left h] at hv
    exact inside hv
  have hom (p : Nat.Primes) (h : p.val ∉ S) : Outside Idx (coverPoly (orient a b)) p := by
    have hx : p.val ∉ primes a b := fun k => h (hS k)
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {k : ℕ} (hk : 0<k) (hf : p.val ∉ k.primeFactors) : k.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hk.ne'⟩))
    have ap : 0<a := by omega
    have bp : 0<b := by omega
    obtain ⟨h1,h2⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2
    exact unweighted (by omega) h1 h2 rfl
  have bound := spectral Idx _ R he ζ hr hi hN S hp g him hom
  rw [cardIdx,show ((24:ℕ):ℝ)=24 by norm_num,hH] at bound
  exact bound

end
end Read366
#print Read366.Absolute
#print axioms Read366.specialize
