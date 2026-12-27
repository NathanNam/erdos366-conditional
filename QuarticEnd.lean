import QuarticRates
import FourCut

/- Reduction from the two local rate tables and the cyclic comparison to
   the precise finite condition tested by the search. -/
namespace FourPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real QuarticGlobal FourCut366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def Thin (y r w : ℕ) : Prop :=
  ∀ p : Nat.Primes, y.factorization p.val + r.factorization p.val + w.factorization p.val ≤ 1

def block (U k : ℕ) := ∏ p ∈ U.primeFactors.filter (fun p => U.factorization p % 4 = k), p

lemma blockVal (U k p : ℕ) : (block U k).factorization p =
    if p ∈ U.primeFactors ∧ U.factorization p % 4 = k then 1 else 0 := by
  unfold block
  rw [Nat.factorization_prod (fun q h => (Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp h).1).ne_zero), Finsupp.finsetSum_apply]
  have eq := Finset.sum_congr (s₁:=U.primeFactors.filter (fun q => U.factorization q % 4 = k))
    (f:=fun q => q.factorization p) (g:=fun q => if q=p then (1:ℕ) else 0) rfl
    (fun q h => by rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).factorization,
      Finsupp.single_apply])
  simp only [eq,Finset.sum_ite_eq',Finset.mem_filter]

lemma blocks (U : ℕ) : Thin (block U 1) (block U 2) (block U 3) := by
  intro p
  simp only [blockVal]
  split_ifs <;> omega

def baseExp (e : ℕ) := if e % 4 = 0 then e/4 else e/4 - 1

lemma expand {U : ℕ} (hu : 0 < U) (hf : Nat.Full 4 U) :
    ∃ x y r w : ℕ, 0 < x ∧ 0 < y ∧ 0 < r ∧ 0 < w ∧
      U = x^4*y^5*r^6*w^7 ∧ Thin y r w := by
  let x := ∏ p ∈ U.primeFactors, p^(baseExp (U.factorization p))
  have h : U = x^4*(block U 1)^5*(block U 2)^6*(block U 3)^7 := by
    unfold x block
    simp only [Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans (Finset.prod_congr rfl ?_)
    intro p hp
    have hi := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hu.ne').mp (hf p hp)
    unfold baseExp
    split_ifs <;> simp only [one_pow, mul_one, ← pow_mul] <;>
      first | (rw [← pow_add]; congr 1; omega) | (congr 1; omega)
  refine ⟨x,block U 1,block U 2,block U 3,?_,?_,?_,?_,h,blocks U⟩ <;>
    by_contra! e <;> simp [Nat.eq_zero_of_le_zero e] at h <;> omega

lemma small {U T x y r w P : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hw : 0 < w)
    (he : U = x^4*y^5*r^6*w^7) (ht : 0 < T) (adj : T ≤ U+1)
    (low : U < 2^90) (hp : P^4 ∣ T) :
    target x y r w P < 2^bits U := by
  have hl : P ≤ 2^23 := by
    by_contra! hh
    have hn := Nat.pow_le_pow_left hh.le 4
    have hh' := Nat.le_of_dvd ht hp
    omega
  have ub : x^32*y^44*r^55*w^66 ≤ U^10 := by
    rw [he]
    simp only [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right hx (by decide)) (Nat.pow_le_pow_right hy (by decide)))
      (Nat.pow_le_pow_right hr (by decide))) (Nat.pow_le_pow_right hw (by decide))
  exact lt_of_le_of_lt (Nat.mul_le_mul (ub.trans (Nat.pow_le_pow_left low.le 10))
    (Nat.pow_le_pow_left hl 5)) (by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold bits; split <;> decide)

def extra (y r w P : ℕ) (p : Nat.Primes) : ℝ :=
  ((0.6146-0.59795)*5/4)*(y.factorization p.val) +
  ((0.6236-0.59795)*6/4)*(r.factorization p.val) +
  ((0.62898-0.59795)*7/4)*(w.factorization p.val) +
  ((0.2622-0.23479)*4/4)*(P.factorization p.val)

lemma shortCost {e a b c : ℕ} (thin : a+b+c ≤ 1) (lim : 5*a+6*b+7*c ≤ e) :
    (0.59795:ℝ)*e + (0.6146-0.59795)*5*a + (0.6236-0.59795)*6*b +
      (0.62898-0.59795)*7*c ≤ e * shortRate e := by
  have ha : a=0 ∨ a=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  have hc : c=0 ∨ c=1 := by omega
  have limr : 5*(a:ℝ)+6*b+7*c ≤ e := by exact_mod_cast lim
  unfold shortRate
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    try omega
  all_goals split_ifs <;> first | omega | (push_cast at *; linarith)

lemma longCost {f a : ℕ} (lim : 4*a ≤ f) :
    (0.23479:ℝ)*f + (0.2622-0.23479)*4*a ≤ f * longRate f := by
  unfold longRate
  split
  · have : a=0 := by omega
    rw [this]; push_cast; linarith
  · have : 4*(a:ℝ) ≤ f := by exact_mod_cast lim
    linarith

lemma lowerRate {U T x y r w P : ℕ} (ht : 0 < T)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hw : 0 < w) (hp : 0 < P)
    (he : U = x^4*y^5*r^6*w^7) (thin : Thin y r w) (hd : P^4 ∣ T) (p : Nat.Primes) :
    rates U T (bonus U) (extra y r w P) p ≤ localRate U T p := by
  have e : 5*y.factorization p.val + 6*r.factorization p.val +
      7*w.factorization p.val ≤ U.factorization p.val := by
    rw [he, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    omega
  have f : 4*P.factorization p.val ≤ T.factorization p.val := by
    have h := ((Nat.factorization_le_iff_dvd (by positivity) ht.ne').mpr hd) p.val
    simpa only [Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul] using h
  unfold rates localRate extra
  dsimp only
  split_ifs <;> linarith only [shortCost (thin p) e, longCost f]

lemma weighted (g : Global Shape.Local) {U T x y r w P : ℕ} {z : ℤ} (hu : z.natAbs = U)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hw : 0 < w) (ht : 0 < T)
    (he : U = x^4*y^5*r^6*w^7) (thin : Thin y r w) (near : U ≤ T+1) (adj : T ≤ U+1)
    (hp : 0 < P) (hd : P^4 ∣ T)
    (verify : ∀ v, Factored z v → Scores v (7/2) (localRate U T)) :
    target x y r w P < 2^bits U := by
  by_cases low : U < 2^90
  · exact small hx hy hr hw he ht adj low hd
  have big := le_of_not_gt low
  let E : ℝ := ((0.6146-0.59795)*5/4)*log y + ((0.6236-0.59795)*6/4)*log r +
    ((0.62898-0.59795)*7/4)*log w + ((0.2622-0.23479)*4/4)*log P
  have ps : HasPrimeSum (extra y r w P) E :=
    ((((HasPrimeSum.factorization y).const_mul _).add
      ((HasPrimeSum.factorization r).const_mul _)).add
      ((HasPrimeSum.factorization w).const_mul _)).add ((HasPrimeSum.factorization P).const_mul _)
  have score : ∀ v, Factored z v → Scores v (7/2) (rates U T (bonus U) (extra y r w P)) := by
    intro v h p σ
    obtain ⟨d,localD,tot⟩ := verify v h p σ
    exact ⟨d,localD,le_trans (mul_le_mul_of_nonneg_left
      (lowerRate ht hx hy hr hw hp he thin hd p) (by norm_num)) tot⟩
  have h := assembled g hu big (by norm_num : (1:ℝ) < 7/2) ps score
  apply FourCut366.bound (p:=P) (G:=gain U T y r w P / 4 - log 3)
    hx hy hr hw hp he ht near big
  · linarith
  · unfold gain arch boost
    unfold bonus at h
    dsimp [E] at h
    split_ifs at * <;> linarith only [h]

/-- The bounded scan. Only a single extra prime at a time is tested.
    The condition for P=1 is stated separately. -/
def EmptyScan : Prop :=
  ∀ (x y r w T : ℕ), 0 < x → 0 < y → 0 < r → 0 < w → Thin y r w →
  let U := x^4*y^5*r^6*w^7
  1 < U → 0 < T → (U=T+1 ∨ T=U+1) → Nat.Full 3 T →
  target x y r w 1 < 2^bits U →
  (∀ p : Nat.Primes, p.val^4 ∣ T → target x y r w p.val < 2^bits U) → False

theorem reduce (g : Global Shape.Local) (scan : EmptyScan)
    (verify : ∀ (z : ℤ) (v : Fin 4 → Qbar), Factored z v → z ≠ 0 → z-1 ≠ 0 →
      Nat.Full 4 z.natAbs → Nat.Full 3 (z-1).natAbs →
      Scores v (7/2) (localRate z.natAbs (z-1).natAbs))
    {U T : ℕ} (hu : 0 < U) (ht : 0 < T) (near : U = T+1 ∨ T = U+1)
    (hf : Nat.Full 4 U) (hg : Nat.Full 3 T) : False := by
  have h1 : 1 < U := by
    by_contra! hh
    have : T = 2 := by omega
    subst T
    have h2 := hg 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_refl _,by decide⟩)
    exact (by decide : ¬ (2:ℕ)^3 ∣ 2) h2
  have ex : ∃ z : ℤ, z.natAbs = U ∧ (z-1).natAbs = T := by
    rcases near with h|h
    · exact ⟨U, by omega,by omega⟩
    · exact ⟨-(U:ℤ),by omega,by omega⟩
  obtain ⟨z,hz,hz'⟩ := ex
  have ok : ∀ v, Factored z v → Scores v (7/2) (localRate U T) := by
    intro v h
    rw [← hz, ← hz']
    exact verify z v h (by omega) (by omega) (hz.symm ▸ hf) (hz'.symm ▸ hg)
  obtain ⟨x,y,r,w,hx,hy,hr,hw,he,thin⟩ := expand hu hf
  have b {P : ℕ} (hp : 0 < P) (hd : P^4 ∣ T) :=
    weighted g hz hx hy hr hw ht he thin (by omega) (by omega) hp hd ok
  subst he
  exact scan x y r w T hx hy hr hw thin h1 ht near hg (b (P:=1) (by decide) (by simp))
    (fun p h => b p.property.pos h)

end
end FourPair
#print axioms FourPair.expand
#print axioms FourPair.small
#print axioms FourPair.lowerRate
#print axioms FourPair.weighted
#print axioms FourPair.reduce
