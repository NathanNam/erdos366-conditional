import SmallProfile
import Finish93

/- A single estimate on all large consecutive integers. Only the final
   specialization uses the two multiplicity conditions of problem 366. -/
noncomputable section
namespace Profile366
open Finset Real Weighted93
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option exponentiation.threshold 1000

def pick (p m : ℕ) : Pair × Pair :=
  (if p=2 then binaryW m else if p=3 then ternaryW m else ordinaryW m,second)

def usePlan (a : ℕ) : Plan := fun p => pick p (a.factorization p)

def loss (m r : ℕ) : ℕ :=
  if m=1 then 69 else if m=2 then 58 else if r=1 then 53 else 0

def penalty (a b : ℕ) : ℕ :=
  ∏ p ∈ primes a b, p^loss (a.factorization p) (b.factorization p)

def debit (p : ℕ) : ℝ :=
  (if p=2 then 0.09375 else 0) + (if p=3 then 0.60 else 0)

theorem row_bound (p m r : ℕ) (hr : r=1 → m=0) :
    price m - score p m r (pick p m) ≤ debit p + Weighted93.slope*(loss m r : ℝ)/2 := by
  by_cases bad : irregular m r
  · rw [score,ite_eq_left bad,price_eq]
    by_cases rr : r=1
    · have := hr rr
      subst m;subst r
      by_cases p2 : p=2
      · subst p;norm_num [debit,loss,Weighted93.slope,rate]
      by_cases p3 : p=3
      · subst p;norm_num [debit,loss,Weighted93.slope,rate]
      norm_num [p2,p3,debit,loss,Weighted93.slope,rate]
    rcases bad with h|h|h
    · subst m
      by_cases p2 : p=2
      · subst p;norm_num [debit,loss,Weighted93.slope,rate]
      by_cases p3 : p=3
      · subst p;norm_num [debit,loss,Weighted93.slope,rate]
      norm_num [p2,p3,rr,debit,loss,Weighted93.slope,rate]
    · subst m
      by_cases p2 : p=2
      · subst p;norm_num [debit,loss,Weighted93.slope,rate]
      by_cases p3 : p=3
      · subst p;norm_num [debit,loss,Weighted93.slope,rate]
      norm_num [p2,p3,rr,debit,loss,Weighted93.slope,rate]
    exact (rr h).elim
  have good := bad
  unfold irregular at good
  have hm : m=0 ∨ 3≤m := by omega
  have l : loss m r=0 := by
    simp [loss,show m≠1 by omega,show m≠2 by omega,show r≠1 by omega]
  rw [score,ite_eq_right bad,l]
  by_cases p2 : p=2
  · subst p;simpa [pick,debit] using two_bound (at_two m hm)
  by_cases p3 : p=3
  · subst p;simpa [pick,debit] using three_bound (at_three m r hm)
  simp only [pick,debit,ite_eq_right p2,ite_eq_right p3,Nat.cast_zero,mul_zero,zero_div,add_zero]
  exact sub_nonpos.mpr (ordinary_bound (at_ordinary m hm))

theorem prime_mem {a b p : ℕ} (h : p ∈ primes a b) : Nat.Prime p := by
  simp only [primes,mem_insert,mem_union] at h
  rcases h with rfl|rfl|h|h
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact Nat.prime_of_mem_primeFactors h
  · exact Nat.prime_of_mem_primeFactors h

theorem disjoint {a b p : ℕ} (hb : 0<b) (adj : a+1=b ∨ b+1=a)
    (hp : Nat.Prime p) (hr : b.factorization p=1) : a.factorization p=0 := by
  have pb := (hp.dvd_iff_one_le_factorization hb.ne').mpr hr.ge
  apply Nat.factorization_eq_zero_of_not_dvd
  intro pa
  rcases adj with e|e
  · rw [←e] at pb
    exact hp.not_dvd_one ((Nat.dvd_add_right pa).mp pb)
  · rw [←e] at pa
    exact hp.not_dvd_one ((Nat.dvd_add_right pb).mp pa)

theorem penalty_pos (a b : ℕ) : 0<penalty a b :=
  Finset.prod_pos fun _ hp => pow_pos (prime_mem hp).pos _

theorem log_penalty (a b : ℕ) :
    ∑ p ∈ primes a b, (loss (a.factorization p) (b.factorization p) : ℝ)*log p =
      log (penalty a b) := by
  unfold penalty
  rw [Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,log_pow]
  intro p hp
  have : 0<p := (prime_mem hp).pos
  positivity

theorem price_sum {a b : ℕ} (ha : 0<a) :
    ∑ p ∈ primes a b, price (a.factorization p) * log p =
      log a/12 + Weighted93.slope*log (weight a)/2 := by
  have hs : a.primeFactors ⊆ primes a b := fun p hp => by simp [primes,hp]
  rw [← log_sum ha hs (fun _ hp => prime_mem hp), ← log_weight hs, Finset.mul_sum,
    div_eq_mul_inv, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold price
  ring

theorem charge_sum (a b : ℕ) :
    ∑ p ∈ primes a b, debit p * log p = 0.09375*log 2+0.60*log 3 := by
  simp [debit,add_mul,ite_mul,Finset.sum_add_distrib,primes]

theorem cost_sum (a b : ℕ) :
    ∑ p ∈ primes a b, (debit p + Weighted93.slope*(loss (a.factorization p) (b.factorization p):ℝ)/2)*log p =
      0.09375*log 2+0.60*log 3 + Weighted93.slope * log (penalty a b)/2 := by
  rw [←charge_sum a b,←log_penalty a b,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring

theorem weighted (q : QuarticProfile) {a b : ℕ} (ha : 2^60≤a)
    (adj : a+1=b ∨ b+1=a) : weight a < 2^186 * penalty a b := by
  have u := upper q ha adj (usePlan a)
  have ha' : 0<a := by omega
  have hb : 0<b := by omega
  have row (p : ℕ) (hp : p ∈ primes a b) :
      price (a.factorization p)*log p - score p (a.factorization p) (b.factorization p) (usePlan a p)*log p ≤
      (debit p+Weighted93.slope*(loss (a.factorization p) (b.factorization p):ℝ)/2)*log p := by
    rw [←sub_mul]
    exact mul_le_mul_of_nonneg_right (row_bound _ _ _ (disjoint hb adj (prime_mem hp)))
      (Real.log_natCast_nonneg _)
  have h := sum_le_sum row
  rw [sum_sub_distrib,price_sum ha',cost_sum] at h
  unfold localSum at u
  by_contra! bad
  have hpos := penalty_pos a b
  have lb := log_le_log (by positivity : (0:ℝ)<2^186*penalty a b)
    (by exact_mod_cast bad : (2:ℝ)^186*penalty a b ≤ weight a)
  rw [log_mul (by positivity) (by positivity),log_pow] at lb
  norm_num only [Nat.cast_ofNat] at lb
  unfold Weighted93.slope rate at h
  linarith only [lb,u,h,Real.log_two_gt_d9,Weighted93.log3]

end Profile366
end
#check Profile366.weighted
#print axioms Profile366.row_bound
#print axioms Profile366.weighted
