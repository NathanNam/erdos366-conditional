import CubeBound

/- A general inequality for two consecutive powerful numbers. -/
namespace PowerfulPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real QuarticGlobal CubePair
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option exponentiation.threshold 3000

def part (F : ℕ → ℕ) (n : ℕ) := ∏ p ∈ n.primeFactors, p ^ F (n.factorization p)
def smallExp (e : ℕ) := if e = 2 then 1 else 0
def highExp (e : ℕ) := if 4 ≤ e then e else 0
def A := part smallExp
def H := part highExp

lemma partPos (F : ℕ → ℕ) (n : ℕ) : 0 < part F n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma partVal (F : ℕ → ℕ) (hf : F 0 = 0) {n : ℕ} (hn : 0 < n) (p : Nat.Primes) :
    (part F n).factorization p.val = F (n.factorization p.val) := by
  unfold part
  rw [Nat.factorization_prod (fun q h => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors h).ne_zero), Finsupp.finsetSum_apply]
  have eq := Finset.sum_congr (s₁:=n.primeFactors)
    (f:=fun q => (q^F (n.factorization q)).factorization p.val)
    (g:=fun q => if q=p.val then F (n.factorization q) else 0) rfl
    (fun q h => by
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors h).factorization,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      split <;> simp)
  rw [eq,Finset.sum_ite_eq']
  split
  · rfl
  · next h =>
    have hd : ¬ p.val ∣ n := fun d => h (Nat.mem_primeFactors.mpr ⟨p.property,d,hn.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hd,hf]

lemma highLe {n : ℕ} (hn : 0 < n) : H n ≤ n := by
  unfold H part
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').ge
  apply Finset.prod_le_prod
  intro p hp
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
  unfold highExp; split <;> omega

def charge (U T : ℕ) (p : Nat.Primes) : ℝ :=
      0.551348/4 * U.factorization p.val + 0.248906/4 * T.factorization p.val
    + 0.033976/4 * (H U).factorization p.val + 0.025816/4 * (H T).factorization p.val
    - 1.205696/4 * (A U).factorization p.val - 1.125812/4 * (A T).factorization p.val
    - (if p.val=3 then 1 else 0)

def total (U T : ℕ) : ℝ :=
      0.551348/4 * log U + 0.248906/4 * log T
    + 0.033976/4 * log (H U) + 0.025816/4 * log (H T)
    - 1.205696/4 * log (A U) - 1.125812/4 * log (A T) - log 3

lemma price (U T : ℕ) : HasPrimeSum (charge U T) (total U T) :=
  (((((((HasPrimeSum.factorization U).const_mul _).add
    ((HasPrimeSum.factorization T).const_mul _)).add
    ((HasPrimeSum.factorization (H U)).const_mul _)).add
    ((HasPrimeSum.factorization (H T)).const_mul _)).sub
    ((HasPrimeSum.factorization (A U)).const_mul _)).sub
    ((HasPrimeSum.factorization (A T)).const_mul _)).sub HasPrimeSum.three

lemma paid (e : ℕ) :
    0.551348*(e:ℝ) + 0.033976*highExp e - 1.205696*smallExp e ≤
    (if e=2 then -0.103 else (e:ℝ)*rate true e) := by
  have he : 0 ≤ (e:ℝ) := by positivity
  simp only [rate,r3,r4,r5,highExp,smallExp,ite_true]
  split_ifs <;> first | omega | (try subst e); (push_cast; linarith)

lemma paidT (e : ℕ) :
    0.248906*(e:ℝ) + 0.025816*highExp e - 1.125812*smallExp e ≤
    (if e=2 then -0.628 else (e:ℝ)*rate false e) := by
  have he : 0 ≤ (e:ℝ) := by positivity
  simp only [rate,r3,r4,r5,highExp,smallExp,Bool.false_eq_true,ite_false]
  split_ifs <;> first | omega | (try subst e); (push_cast; linarith)

def scoreAt (U T : ℕ) (p : Nat.Primes) : ℝ :=
  let e := U.factorization p.val
  let f := T.factorization p.val
  ((if e=2 then -0.103 else (e:ℝ)*rate true e) + (if f=2 then -0.628 else (f:ℝ)*rate false f))/4 -
    (if p.val=3 then 1 else 0)

lemma lower {U T : ℕ} (hu : 0 < U) (ht : 0 < T) (p : Nat.Primes) :
    charge U T p ≤ scoreAt U T p := by
  unfold charge H A scoreAt
  dsimp only
  rw [partVal highExp rfl hu, partVal highExp rfl ht, partVal smallExp rfl hu, partVal smallExp rfl ht]
  linarith only [paid (U.factorization p.val), paidT (T.factorization p.val)]

lemma close {M n : ℕ} (lo : 1000 ≤ n) (hn : n ≤ M) (near : M ≤ n+1) :
    log M ≤ log n + 0.001 := by
  have pu : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have pt : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have large : (1000:ℝ) ≤ n := by exact_mod_cast lo
  have ne : (M:ℝ) ≤ n + 1 := by exact_mod_cast near
  have rr : (M:ℝ) / n ≤ 1.001 := (div_le_iff₀ pt).mpr (by linarith only [large,ne])
  have e := log_le_sub_one_of_pos (div_pos pu pt)
  rw [log_div pu.ne' pt.ne'] at e
  linarith only [rr,e]

lemma finish {U T : ℕ} (hu : 0 < U) (ht : 0 < T) (near : U=T+1 ∨ T=U+1)
    (input : 2^90 ≤ U → total U T ≤ log U/6 + log 16/6 + 0.0001 + log 3/2 +
      max 0 (log 12 + budget q)) :
    (max U T)^16 * (H U)^4 * (H T)^3 < 2^2768 * (A U)^145 * (A T)^135 := by
  have hu' : 0 < H U := partPos _ _
  have ht' : 0 < H T := partPos _ _
  have ha : 0 < A U := partPos _ _
  have hb : 0 < A T := partPos _ _
  have hm : 0 < max U T := by omega
  by_cases sm : U < 2^90
  · have mx : max U T ≤ 2^90 := by omega
    have h₁ := (highLe hu).trans (le_max_left U T)
    have h₂ := (highLe ht).trans (le_max_right U T)
    have low : 2^2768 ≤ 2^2768 * (A U)^145 * (A T)^135 :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos ha _)) (Nat.le_mul_of_pos_right _ (pow_pos hb _))
    refine lt_of_lt_of_le (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left mx 16)
      (Nat.pow_le_pow_left (h₁.trans mx) 4)) (Nat.pow_le_pow_left (h₂.trans mx) 3)) ?_) low
    rw [← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have inp := input (by omega)
  unfold total at inp
  have uu := close (M:=max U T) (n:=U) (by omega) (le_max_left _ _) (by omega)
  have tt := close (M:=max U T) (n:=T) (by omega) (le_max_right _ _) (by omega)
  have up := Real.log_le_log (show 0 < (U:ℝ) by exact_mod_cast hu)
    (show (U:ℝ) ≤ (max U T:ℕ) by exact_mod_cast le_max_left U T)
  have yn := Real.log_nonneg (show (1:ℝ) ≤ H U by exact_mod_cast hu')
  have zn := Real.log_nonneg (show (1:ℝ) ≤ H T by exact_mod_cast ht')
  have an := Real.log_nonneg (show (1:ℝ) ≤ A U by exact_mod_cast ha)
  have bn := Real.log_nonneg (show (1:ℝ) ≤ A T by exact_mod_cast hb)
  by_contra! high
  have lower : 2768 * log 2 + 145 * log (A U) + 135 * log (A T) ≤
      16 * log ↑(max U T) + 4 * log (H U) + 3 * log (H T) := by
    have hh := log_le_log (show 0 < (2:ℝ)^2768 * A U^145 * A T^135 by positivity)
      (show (2:ℝ)^2768 * A U^145 * A T^135 ≤ ((max U T:ℕ):ℝ)^16 * (H U:ℝ)^4 * (H T:ℝ)^3 by
        exact_mod_cast high)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow,log_pow,log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  linarith only [inp,uu,tt,up,yn,zn,an,bn,lower,CubePair.cost,log_two_gt_d9]

end
end PowerfulPair
#print axioms PowerfulPair.finish
#print axioms PowerfulPair.lower
