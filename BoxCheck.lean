import RoughFull
import RoughTest
import ScanRows

/-! Verification of individual witnesses for the small part outside the
weighted scan. Only integer arithmetic is needed to check a witness. -/
namespace Weighted93
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Test divisors in [a,a+2^n). Stop when the least possible
divisor already exceeds the square root. -/
private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (p < a^2 ∨ p % a ≠ 0)
  | n+1, a => decide (p < a^2) || (trial p n a && trial p n (a+2^n))

private theorem trial_spec {p n a m : ℕ} (h : trial p n a) (hl : a ≤ m)
    (hu : m < a + 2^n) (hs : m^2 ≤ p) : ¬m ∣ p := by
  have hm := (Nat.pow_le_pow_left hl 2).trans hs
  induction n generalizing a with
  | zero =>
    have he : m=a := by rw [pow_zero] at hu; omega
    subst m
    rw [trial,decide_eq_true_eq] at h
    exact fun hd => (h.resolve_left hm.not_gt) (Nat.mod_eq_zero_of_dvd hd)
  | succ n ih =>
    rw [trial,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (h.resolve_left hm.not_gt)
    rw [pow_succ] at hu
    rcases lt_or_ge m (a+2^n) with he|he
    · exact ih h1 hl he hm
    · exact ih h2 he (by omega) ((Nat.pow_le_pow_left he 2).trans hs)

private def smallPrime (p : ℕ) := decide (2 ≤ p ∧ p ≤ 4096) && trial p 6 2

private theorem smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  rw [smallPrime,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hu⟩,he⟩ := h
  by_contra hn
  have hm := Nat.minFac_sq_le_self (by omega) hn
  have hb : p.minFac < 2 + 2^6 := by
    by_contra! hge
    have hv := (Nat.pow_le_pow_left hge 2).trans (hm.trans hu)
    norm_num at hv
  exact trial_spec he (Nat.minFac_prime (n:=p) (by omega)).two_le hb hm (Nat.minFac_dvd p)

inductive BoxWitness
  | once (p : ℕ)
  | rough (d r u s t : ℕ)

def BoxWitness.check (b : ℕ) : BoxWitness → Bool
  | .once p => decide (0 < b ∧ smallPrime p = true ∧ b % p = 0 ∧ b % (p^2) ≠ 0)
  | .rough d r u s t => decide (0 < b ∧ b = d*r ∧ Nat.gcd d r = 1 ∧
      0 < r ∧ r < 4097^5 ∧ (P*u)%r = 1 ∧
      s^2 < r ∧ r < (s+1)^2 ∧ t^3 < r ∧ r < (t+1)^3)

private theorem noPower {r n s : ℕ} (h : s^n < r) (h' : r < (s+1)^n) :
    ¬∃ j : ℕ, r = j^n := by
  rintro ⟨j,rfl⟩
  rcases le_or_gt j s with e|e
  · exact h.not_ge (Nat.pow_le_pow_left e n)
  · exact h'.not_ge (Nat.pow_le_pow_left e n)

theorem BoxWitness.sound {b : ℕ} {w : BoxWitness} (h : w.check b = true) :
    ¬ Nat.Full 2 b := by
  intro hf
  cases w with
  | once p =>
    rw [BoxWitness.check,decide_eq_true_eq] at h
    obtain ⟨hb,hp,hd,hs⟩ := h
    exact hs (Nat.mod_eq_zero_of_dvd
      (hf p (Nat.mem_primeFactors.mpr ⟨smallPrime_sound hp,Nat.dvd_of_mod_eq_zero hd,hb.ne'⟩)))
  | rough d r u s t =>
    rw [BoxWitness.check,decide_eq_true_eq] at h
    obtain ⟨hb,he,hc,hr,hu,hp,hs,hs',ht,ht'⟩ := h
    have hfr := full_factor hb hf he (show d.Coprime r from hc)
    exact (roughFull hr hu hfr (roughTest (u:=u) hp)).elim
      (noPower hs hs') (noPower ht ht')

abbrev BoxPair := BoxWitness × BoxWitness

def boxCheck (k : ℕ) : ℕ → List BoxPair → Bool
  | _, [] => true
  | z, w::l => (w.1.check (k*z^5-1) && w.2.check (k*z^5+1)) && boxCheck k (z+1) l

private theorem soundList (k : ℕ) (ws : List BoxPair) (lo : ℕ)
    (h : boxCheck k lo ws = true) (z : ℕ) (hl : lo ≤ z) (hr : z < lo + ws.length) :
    Clean (k*z^5) := by
  induction ws generalizing lo with
  | nil => simp at hr; omega
  | cons w ws ih =>
    rw [boxCheck,Bool.and_eq_true,Bool.and_eq_true] at h
    by_cases he : z = lo
    · subst z
      exact ⟨BoxWitness.sound h.1.1,BoxWitness.sound h.1.2⟩
    · rw [List.length_cons] at hr
      exact ih (lo+1) h.2 (by omega) (by omega)

theorem clearList (k lo hi : ℕ) (ws : List BoxPair)
    (hl : hi < lo + ws.length) (h : boxCheck k lo ws = true) :
    Clear k lo hi := fun z hz hz' => soundList k ws lo h z hz (hz'.trans_lt hl)

theorem clearMerge {k l m n : ℕ} (a : Clear k l m) (b : Clear k (m+1) n) :
    Clear k l n := by
  intro z hl hn
  rcases le_or_gt z m with h|h
  · exact a z hl h
  · exact b z h hn

end Weighted93
#print axioms Weighted93.BoxWitness.sound
#print axioms Weighted93.clearList
#print axioms Weighted93.clearMerge
