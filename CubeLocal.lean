import HarmonicTwo
import Ordinary
import ThreeFree
import ThreeMarked
import Finish93

/- Local estimates for two 3-full neighbours. -/
namespace CubePair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def q : ℝ := 153/40
theorem qpos : 1 < q := by norm_num [q]

def r3 (f : Bool) : ℝ := if f then 0.551348 else 0.248906
def r4 (f : Bool) : ℝ := if f then 0.585324 else 0.274722
def r5 (f : Bool) : ℝ := if f then 0.600751 else 0.286444

def rate (f : Bool) (e : ℕ) : ℝ :=
  if e=3 then r3 f else if e=4 then r4 f else r5 f

theorem numeric (f : Bool) :
    3*r3 f ≤ score q (hex.weightLog f) 3 2 ∧
    4*r4 f ≤ score q (hex.weightLog f) 4 3 ∧
    5*r5 f ≤ score q (hex.weightLog f) 5 4 := by
  cases f <;> simp [r3,r4,r5,q,score,weightLog] <;>
    exact ⟨by beal_num,by beal_num,by beal_num⟩

theorem cost :
    Real.log 16/6 + 0.0001 + Real.log 3/2 +
    max 0 (Real.log 12 + budget q) + Real.log 3 < 4.00402 := by
  unfold budget q
  beal_num

theorem test (f : Bool) {e : ℕ} (he : 3 ≤ e) :
    ∃ c d : ℝ, c ≤ e ∧ d ≤ (e:ℝ)-1 ∧ 0 ≤ d ∧ d ≤ c ∧
      (e:ℝ)*rate f e ≤ score q (hex.weightLog f) c d := by
  by_cases h3 : e=3
  · subst e
    exact ⟨3,2,by norm_num,by norm_num,by norm_num,by norm_num,
      by simpa [rate] using (numeric f).1⟩
  by_cases h4 : e=4
  · subst e
    exact ⟨4,3,by norm_num,by norm_num,by norm_num,by norm_num,
      by simpa [rate] using (numeric f).2.1⟩
  have he' : (5:ℝ) ≤ e := by exact_mod_cast (show 5 ≤ e by omega)
  have pos : 0 ≤ (e:ℝ)/5 := by positivity
  refine ⟨e/5*5,e/5*4,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [score_scale _ _ _ _ pos]
  simp only [rate,ite_eq_right h3,ite_eq_right h4]
  linarith only [mul_le_mul_of_nonneg_left (numeric f).2.2 pos]

theorem marked {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val)
    (f : Bool) (hn : zflag z f ≠ 0)
    (e : ℕ) (he : (zflag z f).natAbs.factorization p.val = e) (hm : 3 ≤ e) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (σ (w i)) (d i)) ∧
    ∑ i, d i = e*rate f e - (if p.val=3 then 4 else 0) := by
  by_cases hp : p.val=3
  · rw [ite_eq_left hp]
    exact Three366.marked_roots hp f hn h σ e he hm qpos (test f hm)
  rw [ite_eq_right hp,sub_zero]
  obtain ⟨c,d,cc,dd,hd,dc,gain⟩ := test f hm
  by_cases p2 : p.val=2
  · obtain ⟨C,hc,eq,prod⟩ := h.flag_two σ p2 f hn
    rw [he] at hc prod
    have alt : (e:ℝ)=3 ∨ 4 ≤ (e:ℝ) := by exact_mod_cast (show e=3 ∨ 4≤e by omega)
    exact HarmonicTwo.benchmark (e:=e) p2 f alt hc (fun i => σ (w i)) eq prod cc dd hd dc gain
  obtain ⟨C,hc,_,eq,prod⟩ := h.flag_odd σ p2 f hn
  rw [he] at hc prod
  have low := p.property.two_le
  exact Ordinary366.benchmark (e:=e) (by omega) f (by exact_mod_cast hm)
    hc (fun i => σ (w i)) eq prod cc dd hd dc gain

def localRate (U T : ℕ) (p : Nat.Primes) : ℝ :=
  let e := U.factorization p.val
  let f := T.factorization p.val
  (e * rate true e + f * rate false f)/4 - (if p.val = 3 then 1 else 0)


theorem verified {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w)
    (h0 : z ≠ 0) (h1 : z-1 ≠ 0)
    (hu : Nat.Full 3 z.natAbs) (ht : Nat.Full 3 (z-1).natAbs) :
    Scores w q (localRate z.natAbs (z-1).natAbs) := by
  intro p σ
  have hn := Int.natAbs_ne_zero.mpr h0
  have hn' := Int.natAbs_ne_zero.mpr h1
  unfold localRate
  dsimp only
  by_cases he : p.val ∣ z.natAbs
  · have hf : ¬ p.val ∣ (z-1).natAbs := by
      intro hf
      have d : (p.val:ℤ) ∣ 1 := by
        simpa using dvd_sub (Int.natCast_dvd.mpr he) (Int.natCast_dvd.mpr hf)
      exact p.property.not_dvd_one (Int.natCast_dvd.mp d)
    have lo := (p.property.pow_dvd_iff_le_factorization hn).mp
      (hu _ (Nat.mem_primeFactors.mpr ⟨p.property,he,hn⟩))
    obtain ⟨d,ad,tot⟩ := marked h p σ true h0 _ rfl lo
    refine ⟨d,ad,?_⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hf,Nat.cast_zero,zero_mul,tot]
    simp only [zflag,ite_true]
    split_ifs <;> linarith
  rw [Nat.factorization_eq_zero_of_not_dvd he,Nat.cast_zero,zero_mul]
  by_cases hf : p.val ∣ (z-1).natAbs
  · have lo := (p.property.pow_dvd_iff_le_factorization hn').mp
      (ht _ (Nat.mem_primeFactors.mpr ⟨p.property,hf,hn'⟩))
    obtain ⟨d,ad,tot⟩ := marked h p σ false h1 _ rfl lo
    refine ⟨d,ad,?_⟩
    rw [tot]
    simp only [zflag,Bool.false_eq_true,ite_false]
    split_ifs <;> linarith
  have ef := Nat.factorization_eq_zero_of_not_dvd hf
  rw [ef,Nat.cast_zero,zero_mul]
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

end
end CubePair
#print axioms CubePair.cost
#print axioms CubePair.numeric
#print axioms CubePair.verified
