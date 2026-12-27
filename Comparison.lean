import LargeRows
import Margin

/-! An averaged specialization of the unrestricted spectral comparison,
using tests on actual outputs. This comparison is an explicit HYPOTHESIS.
The only prime-specific inputs below it are local at 2 and 3. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Profile366 Weighted93 Finset

def orient (a b : ℕ) : ℤ := if a < b then a else -(a:ℤ)

/-- The geometric assumption. At every prime the proposed gain must
work on the actual common lattice. No multiplicities or fallback table
occur in this proposition. Outside S use zero weight and a zero bound. -/
def Comparison : Prop :=
  ∀ a b : ℕ, 36 ≤ a → (a+1=b ∨ b+1=a) →
  ∀ ζ : ℂ, ζ.re= -1/2 → ζ.im^2=3/4 →
    (∀ z ∈ (quartic a b).roots, ∀ U ∈ sixth z, notReal ζ U) →
    ∀ (S : Finset ℕ), primes a b ⊆ S → (∀ q ∈ S, Nat.Prime q) →
    ∀ g : ℕ → ℝ,
    (∀ p : Nat.Primes, Average p (orient a b) (if p.val ∈ S then g p.val else 0)) →
    mass/2*(∑ q ∈ S, g q * Real.log q) - Profile366.contact/2 ≤
      mass/2*markHeight a b ζ + (Spectral93.C + Spectral93.Dplus)/2

theorem valNat (p : Nat.Primes) {k : ℕ} (hk : 0 < k) :
    VExact p.val (k:ℂ_[p]) (k.factorization p.val) := by
  rw [Nat.factorization_def _ p.prop]
  simpa [PadicComplex.coe_eq] using (VExact.natCast (p:=p.val) hk.ne').coe

theorem orientation (p : Nat.Primes) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (adj : a+1=b ∨ b+1=a) :
    VExact p.val ((orient a b:ℤ):ℂ_[p]) (a.factorization p.val) ∧
    VExact p.val ((orient a b + 1:ℤ):ℂ_[p]) (b.factorization p.val) := by
  rcases adj with h|h
  · have e : orient a b = a := by simp [orient,show a<b by omega]
    rw [e,show (a:ℤ)+1=b by omega,Int.cast_natCast,Int.cast_natCast]
    exact ⟨valNat p ha,valNat p hb⟩
  · have e : orient a b = -(a:ℤ) := by simp [orient,show ¬a<b by omega]
    rw [e,show -(a:ℤ)+1= -(b:ℤ) by omega]
    push_cast
    exact ⟨(valNat p ha).neg,(valNat p hb).neg⟩

theorem outside {a b : ℕ} (ha : 0<a) (hb : 0<b) (adj : a+1=b ∨ b+1=a)
    (hn : p.val ∉ primes a b) : Average p (orient a b) 0 := by
  simp only [primes,mem_insert,mem_union,not_or] at hn
  have hp := p.prop.two_le
  have z {k : ℕ} (hk : 0<k) (h : p.val ∉ k.primeFactors) : k.factorization p.val=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hh => h (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hk.ne'⟩))
  obtain ⟨h1,h2⟩ := orientation p ha hb adj
  rw [z ha hn.2.2.1,Nat.cast_zero] at h1
  rw [z hb hn.2.2.2,Nat.cast_zero] at h2
  exact good (by omega) (Or.inl rfl) h1 h2 rfl

theorem highRow {a : ℤ} {m r : ℕ} (hp : 3 < p.val)
    (hm : m=0 ∨ 3≤m) (hr : r=0 ∨ 2≤r)
    (ha : VExact p.val (a:ℂ_[p]) m)
    (hb : VExact p.val ((a+1:ℤ):ℂ_[p]) r) (w : Pair × Pair) :
    Average p a (score p.val m r w) := by
  have hi : ¬ irregular m r := by unfold irregular; omega
  simp only [score,ite_eq_right hi,ite_eq_right (show p.val≠2 by omega),
    ite_eq_right (show p.val≠3 by omega)]
  rcases hm with h|h
  · rw [h,Nat.cast_zero] at ha
    rw [ite_eq_left h]
    exact good hp (by exact_mod_cast hr) ha hb rfl
  · rw [ite_eq_right (by omega : m≠0)]
    exact large hp (by exact_mod_cast h) ha w.1

/-- Each remaining finite-prime task is a local statement for all
signed coefficients. There is no joint condition on the other primes. -/
def AtTwo : Prop :=
  ∀ (p : Nat.Primes), p.val = 2 → ∀ (a : ℤ) (m r : ℕ),
    (m=0 ∨ 3≤m) → (r=0 ∨ 2≤r) →
    VExact p.val (a:ℂ_[p]) m → VExact p.val ((a+1:ℤ):ℂ_[p]) r →
    ∀ w h, Average p a (binary m w h)

def AtThree : Prop :=
  ∀ (p : Nat.Primes), p.val = 3 → ∀ (a : ℤ) (m r : ℕ),
    (m=0 ∨ 3≤m) → (r=0 ∨ 2≤r) →
    VExact p.val (a:ℂ_[p]) m → VExact p.val ((a+1:ℤ):ℂ_[p]) r →
    ∀ w, Average p a (ternary m r w)

theorem regular (twoLocal : AtTwo) (threeLocal : AtThree)
    {a : ℤ} {m r : ℕ} (hm : m=0 ∨ 3≤m) (hr : r=0 ∨ 2≤r)
    (ha : VExact p.val (a:ℂ_[p]) m)
    (hb : VExact p.val ((a+1:ℤ):ℂ_[p]) r) (w : Pair × Pair) :
    Average p a (score p.val m r w) := by
  have hi : ¬ irregular m r := by unfold irregular; omega
  by_cases h2 : p.val = 2
  · rw [score,ite_eq_right hi,ite_eq_left h2]
    exact twoLocal p h2 a m r hm hr ha hb _ _
  by_cases h3 : p.val = 3
  · rw [score,ite_eq_right hi,ite_eq_right h2,ite_eq_left h3]
    exact threeLocal p h3 a m r hm hr ha hb _
  have h := p.prop.two_le
  exact highRow (by omega) hm hr ha hb w

theorem applyComparison (global : Comparison) (twoLocal : AtTwo) (threeLocal : AtThree)
    {a b : ℕ} (ha : 36≤a) (h : Neighbours a b) (w : Plan) :
    mass/2 * localSum a b w - Profile366.contact/2 ≤
      mass/2 * arch a b + (Spectral93.C + Spectral93.Dplus)/2 := by
  obtain ⟨ha',hb,h3,h2,adj⟩ := h
  have u := hexRoot_coords
  have z := global a b ha adj hexRoot u.1 u.2 (fun _ z _ hU => all_nonreal ha z hU u.1 u.2)
    (primes a b) (by rfl) (fun _ hp => prime_mem hp)
    (fun q => score q (a.factorization q) (b.factorization q) (w q))
  rw [mark_height _ _ _ u.1 u.2] at z
  apply z
  intro q
  split
  · obtain ⟨hA,hB⟩ := orientation q ha' hb adj
    exact regular twoLocal threeLocal (gap ha' h3 _ q.prop) (gap hb h2 _ q.prop) hA hB _
  · next he => exact outside ha' hb adj he

theorem original (global : Comparison) (twoLocal : AtTwo) (threeLocal : AtThree)
    (scan : Weighted93.Scan) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  obtain ⟨hi,viol⟩ := counterexample scan hn h2 h3
  have h : Neighbours (n+1) n := ⟨by omega,hn,h3,h2,.inr rfl⟩
  have bound := applyComparison global twoLocal threeLocal (by omega) h (usePlan (n+1))
  unfold excess mass at viol
  unfold mass at bound
  linarith only [bound,viol]

end
end Read366
#print Read366.Comparison
#print Read366.AtTwo
#print Read366.AtThree
#check Read366.original
#print axioms Read366.highRow
#print axioms Read366.applyComparison
#print axioms Read366.original
