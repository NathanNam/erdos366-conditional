import ProfileBound
namespace Profile366
open Finset Weighted93
set_option autoImplicit false

theorem gap {a k : ℕ} (ha : 0<a) (hf : Nat.Full k a) (p : ℕ) (hp : p.Prime) :
    a.factorization p=0 ∨ k ≤ a.factorization p := by
  by_cases d : p ∣ a
  · exact .inr ((hp.pow_dvd_iff_le_factorization ha.ne').mp
      (hf p (Nat.mem_primeFactors.mpr ⟨hp,d,ha.ne'⟩)))
  exact .inl (Nat.factorization_eq_zero_of_not_dvd d)

theorem no_penalty {a b : ℕ} (h : Neighbours a b) : penalty a b=1 := by
  obtain ⟨ha,hb,h3,h2,_⟩ := h
  apply prod_eq_one
  intro p hp
  have a3 := gap ha h3 p (prime_mem hp)
  have b2 := gap hb h2 p (prime_mem hp)
  simp [loss, show a.factorization p≠1 by omega,show a.factorization p≠2 by omega,
    show b.factorization p≠1 by omega]

theorem captured (q : QuarticProfile) {a b : ℕ} (h : Neighbours a b) :
    a ≤ 2^60 ∨ weight a < 2^186 := by
  rcases le_or_gt a (2^60) with small|large
  · exact .inl small
  have v := weighted q large.le h.2.2.2.2
  rw [no_penalty h,mul_one] at v
  exact .inr v

theorem both_directions (q : QuarticProfile) (scan : Weighted93.Scan)
    {a b : ℕ} (h : Neighbours a b) : (a=8 ∧ b=9) ∨ (a=12167 ∧ b=12168) := by
  have v := captured q h
  obtain ⟨x,y,z,hx,hy,hz,sf,ha,hw⟩ := cube_full_factors h.1 h.2.2.1
  obtain ⟨_,hb,_,h2,adj⟩ := h
  rw [hw,ha] at v
  rw [ha] at adj ⊢
  exact scan x y z b hx hy hz hb sf h2 adj (v.imp_right (fun t => t.le))

theorem original (q : QuarticProfile) (scan : Weighted93.Scan) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,h2,h3⟩
  have h : Neighbours (n+1) n := ⟨by omega,hn,h3,h2,.inr rfl⟩
  rcases both_directions q scan h with v|v <;> omega

theorem reverse (q : QuarticProfile) (scan : Weighted93.Scan) {n : ℕ}
    (hn : 0<n) (h3 : Nat.Full 3 n) (h2 : Nat.Full 2 (n+1)) : n=8 ∨ n=12167 := by
  have h : Neighbours n (n+1) := ⟨hn,by omega,h3,h2,.inl rfl⟩
  rcases both_directions q scan h with v|v <;> omega

end Profile366
#print Profile366.QuarticProfile
#print Weighted93.Scan
#check Profile366.weighted
#check Profile366.captured
#check Profile366.both_directions
#check Profile366.original
#check Profile366.reverse
#print axioms Profile366.no_penalty
#print axioms Profile366.captured
#print axioms Profile366.both_directions
#print axioms Profile366.original
#print axioms Profile366.reverse
