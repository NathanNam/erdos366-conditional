import OcticScore
import OcticThree
import OcticTwo

namespace OcticScore
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {p : Nat.Primes} {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}

lemma awayAll (h : Factored X w) (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (σ : Qbar →+* PadicAlgCl p.val)
    (e : (B-1).natAbs.factorization p.val=0) (b : Bool) : Gains σ w (want 0 p b) := by
  have vx := (OcticInput.prod (map_sq σ hx) ha).val
  rw [e,Nat.cast_zero] at vx
  obtain ⟨j,u⟩ := OcticInput.away (map_sq σ hx) hb hf vx
  have coeff := awayCoeff j u
  by_cases h2 : p.val=2
  · have hc := coeff b
    have t : JExact (8*(σ X+ε b)) (if (0:ℕ)=0 then 3 else ((0:ℕ):ℝ)+2)
        ((if (0:ℕ)=0 then 3 else ((0:ℕ):ℝ)+2)-1) := by
      simpa [shift,h2] using hc
    have r := OcticTwo.local_bound h2 b 0 (Or.inl rfl) t (fun i => σ (w i))
      (h.eq_flag σ b) (h.exact_flag σ b t.val)
    simpa [Gains,want,h2] using r
  simp only [shift,ite_eq_right h2,neg_zero,mul_zero,sub_zero] at j coeff
  by_cases h3 : p.val=3
  · simpa [Gains,want,h2,h3] using OcticThree.unmarked h h3 σ j u
  have low := p.property.two_le
  simpa [want,h2,h3] using unmarked h (by omega) σ (coeff true) (coeff false)

lemma markedAll (h : Factored X w) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (m : ℕ) (hm : 3 ≤ m)
    (hc : JExact (8*(σ X+ε b)) (m+2*shift p) (m+2*shift p-1)) :
    Gains σ w (want m p b) := by
  by_cases h2 : p.val=2
  · have mn : m≠0 := by omega
    have t : JExact (8*(σ X+ε b)) (if m=0 then 3 else (m:ℝ)+2)
        ((if m=0 then 3 else (m:ℝ)+2)-1) := by
      simpa [shift,h2,mn] using hc
    have r := OcticTwo.local_bound h2 b m (Or.inr hm) t (fun i => σ (w i))
      (h.eq_flag σ b) (h.exact_flag σ b t.val)
    simpa [Gains,want,h2,unitRate] using r
  simp only [shift,ite_eq_right h2,mul_zero,add_zero] at hc
  by_cases h3 : p.val=3
  · simpa [Gains,want,h2,h3,unitRate] using OcticThree.marked h h3 σ b m hm hc
  have low := p.property.two_le
  simpa [want,h2,h3] using ordinary h (by omega) σ b m hm hc

theorem allScores (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs) :
    Scores w v 3.87 (rate (B-1).natAbs) := by
  intro p σ
  by_cases d : p.val ∣ (B-1).natAbs
  · have hn := Int.natAbs_ne_zero.mpr ha
    have hm := (p.property.pow_dvd_iff_le_factorization hn).mp
      (hg _ (Nat.mem_primeFactors.mpr ⟨p.property,d,hn⟩))
    have m : 3 ≤ ((B-1).natAbs.factorization p.val:ℝ) := by exact_mod_cast hm
    obtain ⟨b,hc⟩ := OcticInput.select m (OcticInput.prod (map_sq σ hx) ha)
    apply pairGains σ (B-1).natAbs b (markedAll h σ b _ hm hc)
    apply markedAll h' σ _ _ hm
    rw [map_neg,negflag]
    exact hc.neg
  have e := Nat.factorization_eq_zero_of_not_dvd d
  apply pairGains σ (B-1).natAbs true
  · rw [e]; exact awayAll h hx hb ha hf σ e _
  · rw [e]; exact awayAll h' (by rw [neg_sq,hx]) hb ha hf σ e _

end
end OcticScore
#print axioms OcticScore.allScores
