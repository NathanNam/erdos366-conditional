import RationalComparison
import BoxClose

/-! Remove the supplement of the small-number scan inside Lean.
For the original orientation only the positive predecessors of
the weighted scan are needed. -/
namespace Weighted93
set_option autoImplicit false

def WeightedOnly : Prop :=
  ∀ x y z b : ℕ, 0 < x → 0 < y → 0 < z → 0 < b →
    Squarefree (y*z) → Nat.Full 2 b →
    (x^3*y^4*z^5+1=b ∨ b+1=x^3*y^4*z^5) →
    x^6*y^11*z^16 ≤ 2^186 →
    (x^3*y^4*z^5=8 ∧ b=9) ∨ (x^3*y^4*z^5=12167 ∧ b=12168)

theorem scan_iff_weighted : Scan ↔ WeightedOnly := by
  constructor
  · exact fun s x y z b hx hy hz hb hsf hf hadj hw => s x y z b hx hy hz hb hsf hf hadj (.inr hw)
  intro s x y z b hx hy hz hb hsf hf hadj h
  by_cases hw : x^6*y^11*z^16 ≤ 2^186
  · exact s x y z b hx hy hz hb hsf hf hadj hw
  have he := beyond_weight hx hy hz (h.resolve_right hw) (lt_of_not_ge hw)
  rcases hadj with ha|ha
  · exact False.elim (he.2 (ha.symm ▸ hf))
  · have hm : x^3*y^4*z^5-1 = b := by omega
    exact False.elim (he.1 (hm.symm ▸ hf))

def Predecessors : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → x^6*y^11*z^16 ≤ 2^186 →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)

theorem predecessor_of_weighted (hs : WeightedOnly) : Predecessors := by
  intro x y z hx hy hz hsf ha hw hf
  have h := hs x y z _ hx hy hz (by omega : 0 < x^3*y^4*z^5-1)
    hsf hf (Or.inr (by omega)) hw
  omega

end Weighted93

namespace Global366
open Weighted93
set_option autoImplicit false

theorem stable_capture (q : StableComparison) {a b : ℕ} (h : Neighbours a b) :
    weight a ≤ 2^186 := by
  have hh := bounded (stable_comparison_iff.mpr q) h
  by_contra! hw
  have ha := hh.resolve_right (not_lt_of_ge hw.le)
  obtain ⟨x,y,z,hx,hy,hz,_,he,hg⟩ := cube_full_factors h.1 h.2.2.1
  rw [hg] at hw
  rw [he] at ha
  have clean := beyond_weight hx hy hz ha hw
  obtain ⟨_,_,_,hf,hadj⟩ := h
  rw [he] at hadj
  rcases hadj with e|e
  · exact clean.2 (e.symm ▸ hf)
  · have e' : b = x^3*y^4*z^5-1 := by omega
    exact clean.1 (e' ▸ hf)

theorem finish_stable (q : StableComparison) (scan : Predecessors) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  have hab : Neighbours (n+1) n := ⟨by omega,hn,h3,h2,.inr rfl⟩
  obtain ⟨x,y,z,hx,hy,hz,hsf,he,hg⟩ := cube_full_factors (Nat.succ_pos _) h3
  have hw := stable_capture q hab
  rw [hg] at hw
  apply scan x y z hx hy hz hsf (by omega) hw
  rw [← he]
  exact h2

theorem finish_rational (q : RationalComparison) (scan : Predecessors) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  finish_stable (stable_comparison_iff.mp (rational_iff.mpr q)) scan

end Global366
#print Weighted93.Predecessors
#check Global366.finish_stable
#check Global366.finish_rational
#print axioms Weighted93.scan_iff_weighted
#print axioms Weighted93.predecessor_of_weighted
#print axioms Global366.stable_capture
#print axioms Global366.finish_stable
#print axioms Global366.finish_rational
