import QuarticBranches
import OrdinaryRates
import Ordinary

/- Assemble the ordinary and binary local gains at every prime except three. -/
namespace FourPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem good {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (h0 : z ≠ 0) (h1 : z-1 ≠ 0)
    (hu : Nat.Full 4 z.natAbs) (ht : Nat.Full 3 (z-1).natAbs)
    (p : Nat.Primes) (hp : p.val ≠ 3) (σ : Qbar →+* PadicAlgCl p.val) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p (7/2) (σ (w i)) (d i)) ∧
    4*localRate z.natAbs (z-1).natAbs p ≤ ∑ i, d i := by
  let roots (i) := σ (w i)
  have low := p.property.two_le
  unfold localRate
  dsimp only
  rw [ite_eq_right hp,sub_zero,← mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rcases branches h0 h1 hu ht p with ⟨he,tf,div⟩|⟨hf,ue,odd⟩|⟨ue,tf,p2⟩
  · rw [tf,Nat.cast_zero,zero_mul,add_zero]
    let e := z.natAbs.factorization p.val
    by_cases p2 : p.val = 2
    · rw [ite_eq_left p2,bonus,ite_eq_left (even_iff_two_dvd.mpr (p2 ▸ div : 2 ∣ z.natAbs))]
      obtain ⟨C,hc,eq,prod⟩ := h.flag_two σ p2 true h0
      apply HarmonicTwo.short (e:=e) (j:=shortRate e) p2 _ hc roots _ prod
      · intro eq4
        have : e=4 := by exact_mod_cast eq4
        simp [shortRate,this]
      · unfold shortRate
        split_ifs <;> norm_num
      · exact_mod_cast (show e = 4 ∨ 5 ≤ e by omega)
      · simpa [ε,roots] using eq
    · rw [ite_eq_right p2,add_zero]
      obtain ⟨C,hc,_,eq,prod⟩ := h.flag_odd σ p2 true h0
      obtain ⟨c,d,cc,dd,hd,dc,gain⟩ := short_bench he
      have ge : (3:ℝ) ≤ e := by exact_mod_cast (show 3 ≤ e by omega)
      obtain ⟨g,ad,tot⟩ := Ordinary366.benchmark (e:=e) (by omega) true ge hc roots eq prod
        cc dd hd dc gain
      exact ⟨g,ad,tot.ge⟩
  · rw [ue,Nat.cast_zero,zero_mul,zero_add]
    let f := (z-1).natAbs.factorization p.val
    by_cases p2 : p.val = 2
    · have odd' : ¬Even z.natAbs := by rwa [even_iff_two_dvd,← p2]
      rw [ite_eq_left p2,bonus,ite_eq_right odd',add_zero]
      obtain ⟨C,hc,eq,prod⟩ := h.flag_two σ p2 false h1
      have alt : (f:ℝ)=3 ∨ 4 ≤ (f:ℝ) := by exact_mod_cast (show f=3 ∨ 4≤f by omega)
      obtain ⟨g,ad,tot⟩ := HarmonicTwo.long (e:=f) p2 alt hc roots
        (by simpa [ε,roots,sub_eq_add_neg] using eq) (by simpa [ε,roots,zflag,f] using prod)
      have test : (f:ℝ)=3 ↔ f=3 := by exact_mod_cast (Iff.rfl : f=3 ↔ f=3)
      simp only [test] at tot
      exact ⟨g,ad,tot.ge⟩
    · rw [ite_eq_right p2,add_zero]
      obtain ⟨C,hc,_,eq,prod⟩ := h.flag_odd σ p2 false h1
      obtain ⟨c,d,cc,dd,hd,dc,gain⟩ := long_bench hf
      have ge : (3:ℝ) ≤ f := by exact_mod_cast hf
      obtain ⟨g,ad,tot⟩ := Ordinary366.benchmark (e:=f) (by omega) false ge hc roots eq prod
        cc dd hd dc gain
      exact ⟨g,ad,tot.ge⟩
  · obtain ⟨C,D,hc,hd,eq,eq'⟩ := h.flag_away σ p2 h0 h1 ue tf
    exact ⟨fun _ => 0,fun i => Ordinary366.unmarked (by omega) hc hd (eq i) (eq' i),
      by simp [ue,tf,p2]⟩

end
end FourPair
#print axioms FourPair.good

