import CubeLocal
import Mathlib.Analysis.Complex.ExponentialBounds

/- The same quartic comparison in both orientations for two 3-full neighbours.
   No finite scan is used in this file. -/
namespace CubePair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 12000

structure Rep (U : ℕ) where
  x : ℕ
  y : ℕ
  r : ℕ
  hx : 0 < x
  hy : 0 < y
  hr : 0 < r
  eq : U=x^3*y^4*r^5

def Thin (y r : ℕ) : Prop :=
  ∀ p : Nat.Primes, y.factorization p.val + r.factorization p.val ≤ 1

def block (U k : ℕ) := ∏ p ∈ U.primeFactors.filter (fun p => U.factorization p % 3 = k), p

lemma blockVal (U k p : ℕ) : (block U k).factorization p =
    if p ∈ U.primeFactors ∧ U.factorization p % 3 = k then 1 else 0 := by
  unfold block
  rw [Nat.factorization_prod (fun q h => (Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp h).1).ne_zero), Finsupp.finsetSum_apply]
  have eq := Finset.sum_congr (s₁:=U.primeFactors.filter (fun q => U.factorization q % 3 = k))
    (f:=fun q => q.factorization p) (g:=fun q => if q=p then (1:ℕ) else 0) rfl
    (fun q h => by rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).factorization,
      Finsupp.single_apply])
  simp only [eq,Finset.sum_ite_eq',Finset.mem_filter]

lemma blocks (U : ℕ) : Thin (block U 1) (block U 2) := by
  intro p
  simp only [blockVal]
  split_ifs <;> omega

def baseExp (e : ℕ) := if e % 3 = 0 then e/3 else e/3 - 1

lemma expand {U : ℕ} (hu : 0 < U) (hf : Nat.Full 3 U) :
    ∃ A : Rep U, Thin A.y A.r := by
  let x := ∏ p ∈ U.primeFactors, p^(baseExp (U.factorization p))
  have h : U = x^3*(block U 1)^4*(block U 2)^5 := by
    unfold x block
    simp only [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans (Finset.prod_congr rfl ?_)
    intro p hp
    have hi := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hu.ne').mp (hf p hp)
    unfold baseExp
    split_ifs <;> simp only [one_pow, mul_one, ← pow_mul] <;>
      first | (rw [← pow_add]; congr 1; omega) | (congr 1; omega)
  refine ⟨⟨x,block U 1,block U 2,?_,?_,?_,h⟩,blocks U⟩ <;>
    by_contra! e <;> simp [Nat.eq_zero_of_le_zero e] at h <;> omega

variable {U T : ℕ}

def Rep.gain (A : Rep U) (f : Bool) :=
  (3*r3 f/4)*log A.x + (4*r4 f/4)*log A.y + (5*r5 f/4)*log A.r

def Rep.paid (A : Rep U) (f : Bool) (p : Nat.Primes) :=
  (3*r3 f/4)*A.x.factorization p.val + (4*r4 f/4)*A.y.factorization p.val +
  (5*r5 f/4)*A.r.factorization p.val

theorem Rep.price (A : Rep U) (f : Bool) : HasPrimeSum (A.paid f) (A.gain f) :=
  (((HasPrimeSum.factorization _).const_mul _).add
    ((HasPrimeSum.factorization _).const_mul _)).add ((HasPrimeSum.factorization _).const_mul _)

theorem coeff (f : Bool) {e a b c : ℕ} (eq : e=3*a+4*b+5*c) :
    (3*r3 f/4)*a + (4*r4 f/4)*b + (5*r5 f/4)*c ≤ (e:ℝ)*rate f e/4 := by
  by_cases h3 : e=3
  · obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=0 ∧ c=0 := by omega
    rw [h3];simp [rate]
  by_cases h4 : e=4
  · obtain ⟨rfl,rfl,rfl⟩ : a=0 ∧ b=1 ∧ c=0 := by omega
    rw [h4];simp [rate]
  simp only [rate,ite_eq_right h3,ite_eq_right h4]
  rw [eq]
  push_cast
  cases f <;> simp only [r3,r4,r5,ite_true,ite_false,Bool.false_eq_true] <;>
    linarith only [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]

theorem Rep.lower (A : Rep U) (f : Bool) (p : Nat.Primes) :
    A.paid f p ≤ (U.factorization p.val:ℝ)*rate f (U.factorization p.val)/4 := by
  have hx := A.hx
  have hy := A.hy
  have hr := A.hr
  apply coeff
  conv_lhs => rw [A.eq]
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

theorem directed (g : Global Shape.Local) (A : Rep U) (B : Rep T)
    (_hu : 0 < U) (ht : 0 < T) (adj : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) (big : 2^90 ≤ U) :
    4*(A.gain true+B.gain false) - 4/6*log U < 4*4.00402 := by
  have ex : ∃ z : ℤ, z.natAbs = U ∧ (z-1).natAbs = T := by
    rcases adj with h|h
    · exact ⟨U,by omega,by omega⟩
    · exact ⟨-(U:ℤ),by omega,by omega⟩
  obtain ⟨z,hz,hz'⟩ := ex
  obtain ⟨w,h⟩ := factored_exists z
  have sc := verified h (by omega) (by omega) (hz.symm ▸ hf) (hz'.symm ▸ hg)
  rw [hz,hz'] at sc
  have lower : Scores w q (fun p => A.paid true p + B.paid false p -
      (if p.val = 3 then 1 else 0)) := by
    intro p σ
    obtain ⟨d,ad,tot⟩ := sc p σ
    refine ⟨d,ad,?_⟩
    unfold localRate at tot
    dsimp only at tot
    linarith only [A.lower true p,B.lower false p,tot]
  have upper := QuarticGlobal.bound g h hz big qpos
    (((A.price true).add (B.price false)).sub HasPrimeSum.three) lower
  linarith only [upper,cost]


def Rep.weight (A : Rep U) := A.x^100*A.y^193*A.r^275

lemma Rep.pos (A : Rep U) : 0 < A.weight := by
  have hx := A.hx
  have hy := A.hy
  have hr := A.hr
  unfold weight
  positivity

lemma Rep.logs (A : Rep U) :
    log U = 3*log A.x + 4*log A.y + 5*log A.r ∧
    log A.weight = 100*log A.x + 193*log A.y + 275*log A.r := by
  have hx := A.hx
  have hy := A.hy
  have hr := A.hr
  unfold weight
  constructor
  · conv_lhs => rw [A.eq]
    simp only [Nat.cast_mul,Nat.cast_pow]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    norm_num only [log_pow,Nat.cast_ofNat]
  · simp only [Nat.cast_mul,Nat.cast_pow]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    norm_num only [log_pow,Nat.cast_ofNat]

lemma Rep.range (A : Rep U) :
    100/3*log U ≤ log A.weight ∧ log A.weight ≤ 55*log U := by
  obtain ⟨hu,hw⟩ := A.logs
  constructor <;> linarith only [hu,hw,log_natCast_nonneg A.x,log_natCast_nonneg A.y,
    log_natCast_nonneg A.r]

lemma Rep.scale (A : Rep U) :
    0.0040076*log A.weight ≤ 4*(A.gain true + A.gain false)-4/6*log U := by
  obtain ⟨hu,hw⟩ := A.logs
  simp only [gain,r3,r4,r5,ite_true,ite_false,Bool.false_eq_true]
  linarith only [hu,hw,log_natCast_nonneg A.x,log_natCast_nonneg A.y,
    log_natCast_nonneg A.r]

lemma Rep.small (A : Rep U) (lo : U ≤ 2^91) :
    log A.weight ≤ 5005*log 2 := by
  have hw := A.pos
  have eq : A.weight ≤ U^55 := by
    conv_rhs => rw [A.eq]
    simp only [weight,mul_pow,← pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right A.hx (by decide))
      (Nat.pow_le_pow_right A.hy (by decide))) (Nat.pow_le_pow_right A.hr (by decide))
  have ub := eq.trans (Nat.pow_le_pow_left lo 55)
  rw [← pow_mul] at ub
  have out := log_le_log (show 0 < (A.weight:ℝ) by positivity)
    (show (A.weight:ℝ) ≤ 2^(91*55) by exact_mod_cast ub)
  rw [log_pow] at out
  norm_num at out
  exact out

theorem joint (g : Global Shape.Local) (A : Rep U) (B : Rep T)
    (hu : 0 < U) (ht : 0 < T) (adj : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) :
    log A.weight + log B.weight < 11532*log 2 := by
  by_cases big : 2^90 ≤ U ∧ 2^90 ≤ T
  · have left := directed g A B hu ht adj hf hg big.1
    have right := directed g B A ht hu adj.symm hg hf big.2
    linarith only [A.scale,B.scale,left,right,log_two_gt_d9]
  · linarith only [A.small (by omega),B.small (by omega),log_two_gt_d9]

theorem weighted (g : Global Shape.Local) (A : Rep U) (B : Rep T)
    (hu : 0 < U) (ht : 0 < T) (adj : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) :
    A.weight * B.weight < 2^11532 ∧ min A.weight B.weight < 2^5766 := by
  have w : A.weight * B.weight < 2^11532 := by
    by_contra! high
    have ha := A.pos
    have hb := B.pos
    have low : (11532:ℝ)*log 2 ≤ log A.weight+log B.weight := by
      have hh := log_le_log (show 0 < (2:ℝ)^11532 by positivity)
        (show (2:ℝ)^11532 ≤ (A.weight:ℝ)*B.weight by exact_mod_cast high)
      rw [log_mul (by positivity) (by positivity),log_pow] at hh
      norm_num only [Nat.cast_ofNat] at hh
      exact hh
    exact (joint g A B hu ht adj hf hg).not_ge low
  refine ⟨w,?_⟩
  by_contra! high
  obtain ⟨ha,hb⟩ := le_min_iff.mp high
  have hh := Nat.mul_le_mul ha hb
  rw [← pow_add] at hh
  exact w.not_ge hh


theorem upper (g : Global Shape.Local)
    (hu : 0 < U) (ht : 0 < T) (adj : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) : U < 2^173 := by
  obtain ⟨A,_⟩ := expand hu hf
  obtain ⟨B,_⟩ := expand ht hg
  have w := joint g A B hu ht adj hf hg
  by_contra! high
  have lo : (173:ℝ)*log 2 ≤ log U := by
    have hh := log_le_log (show 0 < (2:ℝ)^173 by positivity)
      (show (2:ℝ)^173 ≤ U by exact_mod_cast high)
    rw [log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have close : log U ≤ log T + 0.001 := by
    have pu : (0:ℝ) < U := by exact_mod_cast hu
    have pt : (0:ℝ) < T := by exact_mod_cast ht
    have large : (1000:ℝ) ≤ T := by exact_mod_cast (by omega : 1000 ≤ T)
    have ne : (U:ℝ) ≤ T + 1 := by exact_mod_cast (by omega : U ≤ T+1)
    have rr : (U:ℝ) / T ≤ 1.001 := (div_le_iff₀ pt).mpr (by linarith only [large,ne])
    have e := log_le_sub_one_of_pos (div_pos pu pt)
    rw [log_div pu.ne' pt.ne'] at e
    linarith only [rr,e]
  linarith only [A.range.1,B.range.1,log_two_gt_d9,lo,close,w]

theorem conclusion (g : Global Shape.Local)
    (hu : 0 < U) (ht : 0 < T) (adj : U=T+1 ∨ T=U+1)
    (hf : Nat.Full 3 U) (hg : Nat.Full 3 T) :
    U < 2^173 ∧ T < 2^173 ∧
    ∃ A : Rep U, ∃ B : Rep T, Thin A.y A.r ∧ Thin B.y B.r ∧
      A.weight * B.weight < 2^11532 ∧ min A.weight B.weight < 2^5766 := by
  obtain ⟨A,ha⟩ := expand hu hf
  obtain ⟨B,hb⟩ := expand ht hg
  exact ⟨upper g hu ht adj hf hg,upper g ht hu adj.symm hg hf,
    A,B,ha,hb,weighted g A B hu ht adj hf hg⟩

end
end CubePair

#print axioms CubePair.expand
#print axioms CubePair.directed
#print axioms CubePair.weighted
#print axioms CubePair.conclusion
