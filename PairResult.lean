import PairBound
import OrderTwoLong
import ThreeTwoLong
import OrderTwo
import ThreeTwo

namespace PowerfulPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal CubePair
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option exponentiation.threshold 3000

theorem verified {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (h0 : z ≠ 0) (h1 : z-1 ≠ 0)
    (hu : Nat.Full 2 z.natAbs) (ht : Nat.Full 2 (z-1).natAbs) :
    Scores w q (scoreAt z.natAbs (z-1).natAbs) := by
  intro p σ
  have hn := Int.natAbs_ne_zero.mpr h0
  have hn' := Int.natAbs_ne_zero.mpr h1
  unfold scoreAt
  dsimp only
  by_cases he : p.val ∣ z.natAbs
  · have hf : ¬ p.val ∣ (z-1).natAbs := by
      intro hf
      have d : (p.val:ℤ) ∣ 1 := by
        simpa using dvd_sub (Int.natCast_dvd.mpr he) (Int.natCast_dvd.mpr hf)
      exact p.property.not_dvd_one (Int.natCast_dvd.mp d)
    have lo := (p.property.pow_dvd_iff_le_factorization hn).mp
      (hu _ (Nat.mem_primeFactors.mpr ⟨p.property,he,hn⟩))
    by_cases two : z.natAbs.factorization p.val = 2
    · rw [two,ite_eq_left rfl,Nat.factorization_eq_zero_of_not_dvd hf,ite_eq_right (by decide : ¬(0:ℕ) = 2),Nat.cast_zero,zero_mul]
      by_cases hp : p.val=3
      · obtain ⟨d,ad,tot⟩ := Three366.order_two h σ hp two h0 q
        exact ⟨d,ad,by rw [ite_eq_left hp,tot];norm_num⟩
      obtain ⟨d,ad,tot⟩ := CubePair.two_order h h0 h1 p hp σ two
      exact ⟨d,ad,by rw [ite_eq_right hp];linarith⟩
    rw [ite_eq_right two]
    have high : 3 ≤ z.natAbs.factorization p.val := by omega
    obtain ⟨d,ad,tot⟩ := marked h p σ true h0 _ rfl high
    refine ⟨d,ad,?_⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hf,ite_eq_right (by decide : ¬(0:ℕ) = 2),Nat.cast_zero,zero_mul,tot]
    simp only [zflag,ite_true]
    split_ifs <;> linarith
  simp only [Nat.factorization_eq_zero_of_not_dvd he,show ¬(0:ℕ)=2 by decide,ite_false,Nat.cast_zero,zero_mul]
  by_cases hf : p.val ∣ (z-1).natAbs
  · have lo := (p.property.pow_dvd_iff_le_factorization hn').mp
      (ht _ (Nat.mem_primeFactors.mpr ⟨p.property,hf,hn'⟩))
    by_cases two : (z-1).natAbs.factorization p.val = 2
    · rw [two,ite_eq_left rfl]
      by_cases hp : p.val=3
      · obtain ⟨d,ad,tot⟩ := Three366.order_two_long h σ hp two h1 q
        exact ⟨d,ad,by rw [ite_eq_left hp];linarith⟩
      obtain ⟨d,ad,tot⟩ := CubePair.long_two h h0 h1 p hp σ two
      exact ⟨d,ad,by rw [ite_eq_right hp];linarith⟩
    rw [ite_eq_right two]
    have high : 3 ≤ (z-1).natAbs.factorization p.val := by omega
    obtain ⟨d,ad,tot⟩ := marked h p σ false h1 _ rfl high
    refine ⟨d,ad,?_⟩
    rw [tot]
    simp only [zflag,Bool.false_eq_true,ite_false]
    split_ifs <;> linarith
  have ef := Nat.factorization_eq_zero_of_not_dvd hf
  rw [ef,ite_eq_right (by decide : ¬(0:ℕ) = 2),Nat.cast_zero,zero_mul]
  by_cases h3 : p.val=3
  · rw [h3] at he hf
    obtain ⟨d,ad,tot⟩ := Three366.unmarked_roots h3
      (fun hv => he (Int.natCast_dvd.mp hv)) (fun hv => hf (Int.natCast_dvd.mp hv)) h σ q
    exact ⟨d,ad,by rw [ite_eq_left h3,tot];norm_num⟩
  have p2 : p.val ≠ 2 := by intro hp; rw [hp] at he hf; omega
  have low := p.property.two_le
  obtain ⟨C,D,hc,hd,eq,eq'⟩ := h.flag_away σ p2 h0 h1 (Nat.factorization_eq_zero_of_not_dvd he) ef
  exact ⟨fun _ => 0,fun i => Ordinary366.unmarked (by omega) hc hd (eq i) (eq' i),
    by simp [h3]⟩

theorem general (g : Global Shape.Local) {U T : ℕ}
    (hu : 0 < U) (ht : 0 < T) (near : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 2 U) (hg : Nat.Full 2 T) :
    (max U T)^16 * (H U)^4 * (H T)^3 < 2^2768 * (A U)^145 * (A T)^135 := by
  apply finish hu ht near
  intro big
  have ex : ∃ z : ℤ, z.natAbs = U ∧ (z-1).natAbs = T := by
    rcases near with h|h
    · exact ⟨U, by omega,by omega⟩
    · exact ⟨-(U:ℤ),by omega,by omega⟩
  obtain ⟨z,hz,hz'⟩ := ex
  obtain ⟨w,h⟩ := factored_exists z
  have good := PowerfulPair.verified h (by omega) (by omega) (hz.symm ▸ hf) (hz'.symm ▸ hg)
  rw [hz,hz'] at good
  apply QuarticGlobal.bound g h hz big qpos (price U T)
  intro p σ
  obtain ⟨d,ad,tot⟩ := good p σ
  exact ⟨d,ad,le_trans (mul_le_mul_of_nonneg_left (lower hu ht p) (by norm_num)) tot⟩

lemma noTwice {n : ℕ} (h : Nat.Full 3 n) : A n = 1 := by
  unfold A part
  apply Finset.prod_eq_one
  intro p hp
  have hi := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
    (Nat.mem_primeFactors.mp hp).2.2).mp (h p hp)
  simp [smallExp,show n.factorization p ≠ 2 by omega]

lemma weaken {n : ℕ} (h : Nat.Full 3 n) : Nat.Full 2 n :=
  fun p hp => dvd_trans (pow_dvd_pow p (by decide : 2 ≤ 3)) (h p hp)

theorem original (g : Global Shape.Local) {n : ℕ}
    (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (n+1)^16 * (H n)^4 * (H (n+1))^3 < 2^2768 * (A n)^145 ∧
    (n+1)^16 * (H (n+1))^4 * (H n)^3 < 2^2768 * (A n)^135 := by
  constructor
  · simpa only [max_eq_right (Nat.le_succ n),noTwice hg,one_pow,mul_one] using
      general g hn (Nat.succ_pos n) (.inr rfl) hf (weaken hg)
  · simpa only [max_eq_left (Nat.le_succ n),noTwice hg,one_pow,mul_one] using
      general g (Nat.succ_pos n) hn (.inl rfl) (weaken hg) hf

theorem simple (g : Global Shape.Local) {n : ℕ}
    (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    n+1 < 2^173 * (A n)^9 := by
  have hh := (original g hn hf hg).2
  have ha : 0 < A n := partPos _ _
  have h₁ : 0 < H n := partPos _ _
  have h₂ : 0 < H (n+1) := partPos _ _
  by_contra! high
  have h := Nat.pow_le_pow_left high 16
  rw [mul_pow,← pow_mul, ← pow_mul] at h
  exact hh.not_ge (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (by decide : 135 ≤ 9*16)))
    (le_trans h (le_trans (Nat.le_mul_of_pos_right _ (pow_pos h₂ _))
      (Nat.le_mul_of_pos_right _ (pow_pos h₁ _)))))

end
end PowerfulPair
#print axioms PowerfulPair.verified
#print axioms PowerfulPair.general
#print axioms PowerfulPair.original
#print axioms PowerfulPair.simple
#check PowerfulPair.original
