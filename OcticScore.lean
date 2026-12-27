import OcticInput
import OcticBase
import Three
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds

/- All primes other than 2 and 3, plus the common summation and numerical bound. -/
namespace OcticScore
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option exponentiation.threshold 600

variable {p : Nat.Primes} {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}

def unitRate (b : Bool) : ℝ := if b then 0.54997 else 0.25052
def rate (a : ℕ) (p : Nat.Primes) : ℝ :=
  0.10006125 * a.factorization p.val - (if p.val=2 then 1 else 0) - (if p.val=3 then 1 else 0)

lemma price (a : ℕ) : HasPrimeSum (rate a) (0.10006125*log a - log 2 - log 3) :=
  ((((HasPrimeSum.factorization a).const_mul _).sub HasPrimeSum.two).sub HasPrimeSum.three)

lemma scalar (b : Bool) : 3*unitRate b ≤ score 3.87 (hex.weightLog b) 3 2 := by
  cases b <;> simp [unitRate,score,weightLog] <;> beal_num

def Gains (σ : Qbar →+* PadicAlgCl p.val) (w : Fin 4 → Qbar) (gain : ℝ) : Prop :=
   ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (w i)) (d i)) ∧ gain ≤ ∑ i,d i

lemma ordinary (h : Factored X w) (hp : 3 < p.val) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (m : ℕ) (hm : 3 ≤ m)
    (hc : JExact (8*(σ X+ε b)) m ((m:ℝ)-1)) : Gains σ w (m*unitRate b) := by
  have hi : (3:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a,d,c1,d1,d2,d3,lo⟩ := Three366.benchmark (by norm_num) hi
    le_rfl (by norm_num) (by norm_num) (by norm_num) (scalar b)
  obtain ⟨f,fl,ft⟩ := Ordinary366.benchmark hp b hi hc (fun i => σ (w i))
    (h.eq_flag σ b) (h.exact_flag σ b hc.val) c1 d1 d2 d3 lo
  exact ⟨f,fl,ft.ge⟩

lemma unmarked (h : Factored X w) (hp : 3 < p.val) (σ : Qbar →+* PadicAlgCl p.val)
    (h1 : JExact (8*(σ X+ε true)) 0 0) (h2 : JExact (8*(σ X+ε false)) 0 0) :
    Gains σ w 0 := by
  refine ⟨fun _ => 0, fun i => Ordinary366.unmarked hp h1 h2.val ?_ ?_, by simp⟩
  · simpa only [ε,ite_true,mul_one] using h.eq_flag σ true i
  · simpa [ε,sub_eq_add_neg] using h.eq_flag σ false i

def want (m : ℕ) (p : Nat.Primes) (b : Bool) : ℝ :=
  m*unitRate b - (if p.val=2 then 4 else 0) - (if p.val=3 then 4 else 0)

lemma pairGains (σ : Qbar →+* PadicAlgCl p.val) (a : ℕ) (b : Bool)
    (one : Gains σ w (want (a.factorization p.val) p b))
    (two : Gains σ v (want (a.factorization p.val) p (!b))) :
    ∃ d : Bool × Fin 4 → ℝ, (∀ i, hex.Local p 3.87 (σ (pair w v i)) (d i)) ∧
      8*rate a p ≤ ∑ i,d i := by
  obtain ⟨d,hd,sd⟩ := one
  obtain ⟨t,ht,st⟩ := two
  refine ⟨fun i => if i.1 then d i.2 else t i.2,?_,?_⟩
  · rintro ⟨u,i⟩
    cases u
    · exact ht i
    · exact hd i
  · rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Bool.false_eq_true,ite_false,ite_true]
    unfold rate
    cases b <;> simp only [want,unitRate,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] at sd st <;> split_ifs at * <;> linarith

lemma numeric :
    log 8/6 + 0.0001 + log 3/2 + max 0 (log 24 + budget 3.87) + log 2 + log 3 < 5.284 := by
  unfold budget
  beal_num

lemma finish {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (near : a=b+1 ∨ b=a+1)
    (ineq : 2^182 ≤ b → 0.10006125 * log a - log 2 - log 3 ≤
      log b/12 + log 8/6 + 0.0001 + log 3/2 + max 0 (log 24 + budget 3.87)) :
    max a b < 2^456 := by
  by_contra! high
  have low : 2^182 ≤ b := by omega
  have ma : max a b ≤ a+1 := by omega
  have ub : log b ≤ log ↑(max a b) := log_le_log (by positivity)
    (by exact_mod_cast le_max_right a b)
  have lo : (456:ℝ)*log 2 ≤ log ↑(max a b) := by
    have u := log_le_log (show 0 < (2:ℝ)^456 by positivity)
      (show (2:ℝ)^456 ≤ ↑(max a b) by exact_mod_cast high)
    rwa [log_pow,Nat.cast_ofNat] at u
  have ca : log ↑(max a b) ≤ log a + 0.001 := by
    have la : (1000:ℝ) ≤ a := by exact_mod_cast (show 1000 ≤ a by omega)
    have pa : 0 < (a:ℝ) := by positivity
    have pm : 0 < (↑(max a b):ℝ) := by positivity
    have m : (↑(max a b):ℝ) ≤ a+1 := by exact_mod_cast ma
    have rr : (↑(max a b):ℝ) / a ≤ 1.001 :=
      (div_le_iff₀ pa).mpr (by linarith only [la,m])
    have e := log_le_sub_one_of_pos (div_pos pm pa)
    rw [log_div pm.ne' pa.ne'] at e
    linarith only [rr,e]
  linarith only [ineq low,numeric,ub,lo,ca,log_two_gt_d9]

end
end OcticScore
#print axioms OcticScore.ordinary
#print axioms OcticScore.unmarked
#print axioms OcticScore.pairGains
#print axioms OcticScore.finish
