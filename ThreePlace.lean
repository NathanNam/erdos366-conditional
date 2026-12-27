import ThreeMarked
import QuarticBranches
import OrdinaryRates

namespace FourPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal
noncomputable section
set_option autoImplicit false

private theorem no_three {z : ℤ} (h : z ≠ 0) {p : Nat.Primes} (hp : p.val = 3)
    (e : z.natAbs.factorization p.val = 0) : ¬ (3:ℤ) ∣ z := by
  intro h3
  have v : (p.val : ℤ) ∣ z := by simpa [hp] using h3
  have a := (p.property.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h)
    (k:=1)).mp (by simpa using Int.natCast_dvd.mp v)
  omega

theorem at_three {z : ℤ} {w : Fin 4 → Qbar} {p : Nat.Primes} (h : Factored z w)
    (h0 : z ≠ 0) (h1 : z-1 ≠ 0)
    (hu : Nat.Full 4 z.natAbs) (ht : Nat.Full 3 (z-1).natAbs)
    (σ : Qbar →+* PadicAlgCl p.val) (hp : p.val = 3) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p (7/2) (σ (w i)) (d i)) ∧
    4*localRate z.natAbs (z-1).natAbs p ≤ ∑ i, d i := by
  have p2 : p.val ≠ 2 := by omega
  unfold localRate
  dsimp only
  rw [ite_eq_right p2,ite_eq_left hp,add_zero]
  rcases branches h0 h1 hu ht p with ⟨he,tf,_⟩|⟨hf,ue,_⟩|⟨ue,tf,_⟩
  · obtain ⟨g,ad,tot⟩ := Three366.marked_roots hp true h0 h σ _ rfl
      (by simpa [zflag] using (le_trans (by decide : 3 ≤ 4) he))
      (by norm_num : (1:ℝ)<7/2) (short_bench he)
    refine ⟨g,ad,?_⟩
    simp only [zflag,ite_true] at tot
    rw [tf,Nat.cast_zero,zero_mul,add_zero]
    linarith only [tot]
  · obtain ⟨g,ad,tot⟩ := Three366.marked_roots hp false h1 h σ _ rfl
      hf (by norm_num : (1:ℝ)<7/2) (long_bench hf)
    refine ⟨g,ad,?_⟩
    simp only [zflag,Bool.false_eq_true,ite_false] at tot
    rw [ue,Nat.cast_zero,zero_mul,zero_add]
    linarith only [tot]
  · obtain ⟨g,ad,tot⟩ := Three366.unmarked_roots hp (no_three h0 hp ue)
      (no_three h1 hp tf) h σ (7/2)
    exact ⟨g,ad,by norm_num [ue,tf,tot]⟩

end
end FourPair
#print axioms FourPair.at_three

