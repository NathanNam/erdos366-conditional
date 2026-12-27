import Consecutive
import Box200

/-! The conditional endpoints with the old and extended scans. The uniform
cutoff here uses the spectral bound and the local bridge from the Beal
library via Consecutive366. The new box comparison is a hypothesis. -/
namespace Weighted93
set_option autoImplicit false
set_option exponentiation.threshold 1100

def Predecessors200 : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → Squarefree (y*z) →
    1 < x^3*y^4*z^5 → x^6*y^11*z^16 ≤ 2^200 →
    ¬ Nat.Full 2 (x^3*y^4*z^5-1)

theorem old_scan (h : Predecessors200) : Predecessors :=
  fun x y z hx hy hz hsf ha hw => h x y z hx hy hz hsf ha (hw.trans (by decide))

theorem outside200 (scan : Predecessors200) {n : ℕ}
    (hn : 0 < n) (h2 : Nat.Full 2 n) (h3 : Nat.Full 3 (n+1)) :
    2^200 < weight (n+1) ∧ 2^125 < (n+1)^2 ∧ 2^60 < n+1 := by
  obtain ⟨x,y,z,hx,hy,hz,hs,he,hw⟩ := cube_full_factors (n:=n+1) (Nat.succ_pos n) h3
  have hb : 2^200 < weight (n+1) := by
    by_contra! hb
    rw [hw] at hb
    have hh := scan x y z hx hy hz hs (by omega) hb
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  refine ⟨hb,?_⟩
  have hid : weight (n+1)^5 * (x^2*y)^9 = (n+1)^16 := by rw [hw,he]; ring
  have hlt : (2^125:ℕ)^8 < ((n+1)^2)^8 := by
    rw [← pow_mul,← pow_mul,show 125*8=200*5 by decide,pow_mul,show 2*8=16 by decide,← hid]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_left hb (by decide : 5 ≠ 0))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have he' : 2^125 < (n+1)^2 := lt_of_not_ge (fun he => hlt.not_ge (Nat.pow_le_pow_left he 8))
  exact ⟨he',lt_of_not_ge (fun hle => he'.not_ge ((Nat.pow_le_pow_left hle 2).trans (by decide)))⟩

end Weighted93

namespace Global366
open Read366 Weighted93 Profile366
set_option autoImplicit false
set_option exponentiation.threshold 1100

theorem candidate_support {n : ℕ} (hn : 0<n) (h2 : Nat.Full 2 n) (h3 : Nat.Full 3 (n+1)) :
    n+1 < 2^456 ∧ PrimeRange ((primes (n+1) n).subtype Nat.Prime) := by
  have hu := Consecutive366.original_bound hn h2 h3
  have hv : n < 2^456 := (Nat.lt_succ_self _).trans hu
  exact ⟨hu,support_59 (Nat.succ_pos n) hn hu hv h3 h2,
    fun _ hp => support_prime_full (Nat.succ_pos n) hn hu hv h3 h2 hp,
    support_log_full (Nat.succ_pos n) hn hu hv h3 h2⟩

theorem finish_box (q : BoxComparison) (scan : Predecessors) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  obtain ⟨hu,hs⟩ := candidate_support hn h2 h3
  have h : Neighbours (n+1) n := ⟨Nat.succ_pos _,hn,h3,h2,.inr rfl⟩
  obtain ⟨x,y,z,hx,hy,hz,hf,he,hw⟩ := cube_full_factors (n:=n+1) (Nat.succ_pos n) h3
  have hm : 2^186 < weight (n+1) := by
    by_contra! hm
    rw [hw] at hm
    have hbad := scan x y z hx hy hz hf (by omega) hm
    rw [← he,Nat.add_sub_cancel] at hbad
    exact hbad h2
  have ha : 2^60 ≤ n+1 := by
    by_contra! ha
    rw [he] at ha
    rw [hw] at hm
    have hh := (beyond_weight hx hy hz ha.le hm).1
    rw [← he,Nat.add_sub_cancel] at hh
    exact hh h2
  have hv := flex_of_box q ha hu hs
  rw [← show orient (n+1) n = -((n+1:ℕ):ℤ) from by simp [orient]] at hv
  exact (slack_violation ha h hm.le).not_ge (cover_step_flex (by omega) h hv)

theorem finish_direct (q : Comparison200) (scan : Predecessors200) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  obtain ⟨hu,hs⟩ := candidate_support hn h2 h3
  obtain ⟨hw,_,ha⟩ := outside200 scan hn h2 h3
  have h : Neighbours (n+1) n := ⟨Nat.succ_pos _,hn,h3,h2,.inr rfl⟩
  have hv := flex200 q ha.le hu hs
  rw [← show orient (n+1) n = -((n+1:ℕ):ℤ) from by simp [orient]] at hv
  have hupper := cover_step_flex (by omega) h hv
  unfold tail200 at hupper
  linarith only [hupper,violation200sharp ha.le h hw.le]

theorem finish_interior (q : Interior200) (scan : Predecessors200) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  finish_direct (interior200_iff.mpr q) scan

end Global366
#print Weighted93.Predecessors200
#check Global366.finish_box
#check Global366.finish_direct
#check Global366.finish_interior
#print axioms Weighted93.outside200
#print axioms Global366.candidate_support
#print axioms Global366.finish_box
#print axioms Global366.finish_direct
#print axioms Global366.finish_interior
