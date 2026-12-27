import Places
import ArchMean
import RouteOne

/-! Passing from one nonreal row to the entire polynomial family.
This uses the actual number field, all its embeddings, and local degrees. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

open scoped ComplexConjugate

def Nonreal (e : E →ₐ[ℚ] ℂ) (x y : E) : Prop :=
  e x * conj (e y) ≠ e y * conj (e x)

def Off (S : Finset Nat.Primes) (x y : E) : Prop :=
  ∀ p : Nat.Primes, p ∉ S → ∀ v : PPlace E p.val,
    Free p (atPlace p v x) (atPlace p v y)

def On (S : Finset Nat.Primes) (x y : E) (t : Gains E) : Prop :=
  ∀ p ∈ S, ∀ v : PPlace E p.val,
    Local p (atPlace p v x) (atPlace p v y) (t p v)

/-- The intermediate comparison concerns one mark over a finite Galois
number field. The common finite content is included on the local side. -/
def OneMark : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (x y : E), Nonreal e x y →
    ∀ (S : Finset Nat.Primes) (t : Gains E), Off S x y → On S x y t →
    mass/2 * combined S t - Profile366.contact/2 ≤
      mass * archMean x y + (Spectral93.C + Spectral93.Dplus)/2

theorem average_ineq [Nonempty ι] {S : Finset Nat.Primes} {b : Nat.Primes → ℝ}
    (t : ι → Gains E) (A : ι → ℝ)
    (ht : ∀ p ∈ S, ∀ v : PPlace E p.val, (Fintype.card ι : ℝ)*b p ≤ ∑ i, t i p v)
    (hs : ∀ i, mass/2 * combined S (t i) - Profile366.contact/2 ≤
       mass * A i + (Spectral93.C + Spectral93.Dplus)/2) :
    mass/2 * (∑ p ∈ S, b p * Real.log p.val) - Profile366.contact/2 ≤
       mass * ((∑ i, A i)/(Fintype.card ι : ℝ)) + (Spectral93.C + Spectral93.Dplus)/2 := by
  have h := sum_le_sum (s:=univ) (fun i _ => hs i)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
    sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at h
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  have H := mul_le_mul_of_nonneg_left (weighted_sum S b t ht)
    (show 0 ≤ mass/2 by norm_num [mass])
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_add, mul_left_comm (Fintype.card ι:ℝ) mass, mul_div_cancel₀ _ hn.ne']
  linarith only [h,H]

theorem average_mark [Nonempty ι] [IsGalois ℚ E] (q : OneMark)
    (e : E →ₐ[ℚ] ℂ) (P : Polynomial ℤ) (U : ι → E)
    (hR : ∀ z : ℂ, Read366.evalInt z P = ∏ i, (z-e (U i)))
    (Z : E) (hz : Z^2+Z+1=0) (hn : ∀ i, notReal (e Z) (e (U i)))
    (S : Finset Nat.Primes) (b : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside ι P p (b p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside ι P p) :
    mass/2 * (∑ p ∈ S, b p * Real.log p.val) - Profile366.contact/2 ≤
      mass/2*((∑ i, Real.log (archSq (e Z) (e (U i)))) / (Fintype.card ι : ℝ)) +
        (Spectral93.C+Spectral93.Dplus)/2 := by
  have hh (p : Nat.Primes) (v : PPlace E p.val) :
      ∃ t : ι → ℝ, p ∈ S →
        (∀ i, Local p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) (t i)) ∧
        (Fintype.card ι:ℝ)*b p ≤ ∑ i, t i := by
    by_cases hp : p ∈ S
    · obtain ⟨t,ht⟩ := local_list e P U hR Z hz p v (hin p hp)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hp h)⟩
  choose u hu using hh
  let t : ι → Gains E := fun i p v => u p v i
  let A := fun i => archMean (1-U i) (Z-Z^2*U i)
  have h (i : ι) : mass/2 * combined S (t i) - Profile366.contact/2 ≤
      mass * A i + (Spectral93.C+Spectral93.Dplus)/2 := by
    apply q E e (1-U i) (Z-Z^2*U i)
    · simpa [Nonreal,notReal] using hn i
    · exact fun p hp v => off_list e P U hR Z hz p v (hout p hp) i
    · exact fun p hp v => (hu p v hp).1 i
  have hv := average_ineq (S:=S) (b:=b) t A (fun p hp v => (hu p v hp).2) h
  dsimp only [A] at hv
  rw [arch_sum e P U hR Z hz] at hv
  convert hv using 1
  ring

theorem absolute_of_one (q : OneMark) : Absolute := by
  intro ι ft ne P R hR ζ hr hi hn S hS g hg ho
  have hζ := zeta_eq hr hi
  obtain ⟨E,f,k,G,e,Z,U,rfl,hU⟩ := commonNumberField P R hR ζ hζ
  have he : R = fun i => e (U i) := funext fun i => (hU i).symm
  subst R
  have hz : Z^2+Z+1=0 := e.injective (by simpa using hζ)
  let S' : Finset Nat.Primes := S.subtype Nat.Prime
  have hh (p : Nat.Primes) : p ∈ S' ↔ p.val ∈ S := Finset.mem_subtype
  have hv := average_mark q e P U hR Z hz hn S' (fun p => g p.val)
    (fun p hp => hg p ((hh p).mp hp))
    (fun p hp => ho p (mt (hh p).mpr hp))
  have hsum : (∑ p ∈ S', g p.val * Real.log p.val) = ∑ q ∈ S, g q * Real.log q :=
    Finset.sum_subtype_of_mem (fun q => g q * Real.log q) hS
  rwa [hsum] at hv

theorem erdos366_of_oneMark (q : OneMark) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  route_one (absolute_of_one q) scan

end
end Global366
#print Global366.OneMark
#print axioms Global366.average_ineq
#print axioms Global366.average_mark
#print axioms Global366.absolute_of_one
#print axioms Global366.erdos366_of_oneMark
