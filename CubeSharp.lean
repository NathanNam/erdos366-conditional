import CubeEven
import PairBound
namespace CubePair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal Real
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

def basicRate (U T : ℕ) (p : Nat.Primes) : ℝ :=
  0.551348/4 * U.factorization p.val + 0.248906/4 * T.factorization p.val +
    0.135/4 * (if p.val=2 then 1 else 0) - (if p.val=3 then 1 else 0)

lemma floorRate (e : ℕ) (b : Bool) : (e:ℝ)*r3 b ≤ (e:ℝ)*rate b e := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases b <;> unfold rate <;> split_ifs <;> norm_num [r3,r4,r5]

lemma spare (e : ℕ) (he : 4 ≤ e) : (e:ℝ)*0.551348 + 0.135 ≤ (e:ℝ)*rate true e := by
  have hi : (4:ℝ) ≤ e := by exact_mod_cast he
  unfold rate
  split_ifs <;> first | omega | (simp only [r4,r5,ite_true];linarith)

lemma scoresEven {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (h0 : z ≠ 0) (h1 : z-1 ≠ 0)
    (hu : Nat.Full 3 z.natAbs) (ht : Nat.Full 3 (z-1).natAbs)
    (h2 : 2 ∣ z.natAbs) :
    Scores w q (basicRate z.natAbs (z-1).natAbs) := by
  intro p σ
  obtain ⟨d,ad,tot⟩ := verified h h0 h1 hu ht p σ
  unfold localRate at tot
  dsimp only at tot
  unfold basicRate
  have a := floorRate (z.natAbs.factorization p.val) true
  have b := floorRate ((z-1).natAbs.factorization p.val) false
  simp only [r3,ite_true,Bool.false_eq_true,ite_false] at a b
  by_cases hp : p.val=2
  · have hd : p.val ∣ z.natAbs := hp.symm ▸ h2
    have nz := Int.natAbs_ne_zero.mpr h0
    have low := (p.property.pow_dvd_iff_le_factorization nz).mp
      (hu _ (Nat.mem_primeFactors.mpr ⟨p.property,hd,nz⟩))
    rw [ite_eq_left hp]
    by_cases e : z.natAbs.factorization p.val=3
    · have odd : ¬p.val ∣ (z-1).natAbs := by rw [hp]; omega
      obtain ⟨f,hf,t⟩ := even3 h h0 p hp σ e
      refine ⟨f,hf,?_⟩
      rw [e,Nat.factorization_eq_zero_of_not_dvd odd,ite_eq_right (by omega : p.val≠3)]
      push_cast
      linarith only [t]
    refine ⟨d,ad,?_⟩
    linarith only [spare (z.natAbs.factorization p.val) (by omega), b, tot]
  rw [ite_eq_right hp]
  exact ⟨d,ad,by linarith only [a,b,tot]⟩

theorem even_bound (g : Global Shape.Local) {U T : ℕ}
    (hu : 0 < U) (ht : 0 < T) (near : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) (he : 2 ∣ U) :
    max U T < 2^172 := by
  by_contra! high
  have big : 2^90 ≤ U := by omega
  have ex : ∃ z : ℤ, z.natAbs = U ∧ (z-1).natAbs = T := by
    rcases near with h|h
    · exact ⟨U,by omega,by omega⟩
    · exact ⟨-(U:ℤ),by omega,by omega⟩
  obtain ⟨z,hz,hz'⟩ := ex
  obtain ⟨w,h⟩ := factored_exists z
  have sc := scoresEven h (by omega) (by omega) (hz.symm ▸ hf) (hz'.symm ▸ hg) (hz.symm ▸ he)
  rw [hz,hz'] at sc
  have price : HasPrimeSum (basicRate U T)
      (0.551348/4*log U + 0.248906/4*log T + 0.135/4*log 2 - log 3) :=
    ((((HasPrimeSum.factorization U).const_mul _).add ((HasPrimeSum.factorization T).const_mul _)).add
      (HasPrimeSum.two.const_mul _)).sub HasPrimeSum.three
  have upper := QuarticGlobal.bound g h hz big qpos price sc
  have uu := PowerfulPair.close (M:=max U T) (n:=U) (by omega) (le_max_left _ _) (by omega)
  have tt := PowerfulPair.close (M:=max U T) (n:=T) (by omega) (le_max_right _ _) (by omega)
  have up : log U ≤ log ↑(max U T) := log_le_log (by positivity) (by exact_mod_cast le_max_left U T)
  have lo : (172:ℝ)*log 2 ≤ log ↑(max U T) := by
    have a := log_le_log (show 0 < (2:ℝ)^172 by positivity)
      (show (2:ℝ)^172 ≤ ↑(max U T) by exact_mod_cast high)
    rwa [log_pow,Nat.cast_ofNat] at a
  linarith only [upper,uu,tt,up,lo,cost,log_two_gt_d9]

theorem sharp (g : Global Shape.Local) {U T : ℕ}
    (hu : 0 < U) (ht : 0 < T) (near : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) : max U T < 2^172 := by
  by_cases he : 2 ∣ U
  · exact even_bound g hu ht near hf hg he
  rw [max_comm]
  exact even_bound g ht hu near.symm hg hf (by omega)
end
end CubePair
#print axioms CubePair.scoresEven
#print axioms CubePair.sharp
