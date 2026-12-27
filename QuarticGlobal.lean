import OAI.NumberTheory.Beal.Cyclic.Rational
import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import QuarticArch

/- The local scores remain inputs. This file supplies the conjugate envelope,
   algebraic realization of a rational exponent, finite content and global
   assembly using the public Beal comparison. -/
namespace QuarticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real QuarticArch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def F {K : Type*} [Field K] (z : ℤ) (x : K) :=
  x^4 + 8*(1-2*(z:K))*x^3 + 18*x^2 - 27

def Factored (z : ℤ) (w : Fin 4 → Qbar) : Prop :=
  ∀ x : Qbar, ∏ i, (x-w i) = F z x

variable {z : ℤ} {w : Fin 4 → Qbar}

lemma Factored.root (h : Factored z w) (i : Fin 4) : F z (w i) = 0 := by
  rw [← h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma Factored.map {K : Type*} [Field K] (h : Factored z w)
    (σ : Qbar →+* K) (i : Fin 4) : F z (σ (w i)) = 0 := by
  simpa [F,map_ofNat] using congrArg σ (h.root i)

lemma Factored.nz (h : Factored z w) (i : Fin 4) : w i ≠ 0 := by
  intro hz
  have e := h.root i
  rw [hz] at e
  norm_num [F] at e

lemma Factored.product (h : Factored z w) : ∏ i, w i = -27 := by
  have e := h 0
  simp only [Fin.prod_univ_four,zero_sub,F] at e
  rw [Fin.prod_univ_four]
  linear_combination e

lemma Factored.envelope (h : Factored z w) (h0 : z ≠ 0) (h1 : z ≠ 1) (ω : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ (∀ i, w i ∈ R) := by
  classical
  let R := Finset.univ.image w ∪ Finset.univ.image (fun i => (w i)⁻¹)
  have rep (t : Qbar) (ht : t ∈ R) : ∃ i, t=w i ∨ t=(w i)⁻¹ := by
    rcases Finset.mem_union.mp ht with ht|ht
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,.inl rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨i,.inr rfl⟩
  have present (i : Fin 4) : w i ∈ R ∧ (w i)⁻¹ ∈ R :=
    ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),
     Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩
  refine ⟨R,?_,?_,?_,fun i => (present i).1⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
      Finset.card_image_le Finset.card_image_le).trans (by simp))
  · intro t ht σ
    obtain ⟨i,hi⟩ := rep t ht
    obtain ⟨j,_,eq⟩ := Finset.prod_eq_zero_iff.mp ((h _).trans (h.map σ i))
    have same := sub_eq_zero.mp eq
    rcases hi with rfl|rfl
    · rw [same]
      exact ⟨fun _ => (present j).1,fun _ => (present j).2⟩
    · rw [map_inv₀,same,inv_inv]
      exact ⟨fun _ => (present j).2,fun _ => (present j).1⟩
  · intro t ht
    obtain ⟨i,hi⟩ := rep t ht
    have e := h.root i
    have no1 : w i ≠ 1 := by
      intro he
      rw [he,F] at e
      have ko : (z:Qbar)=0 := by linear_combination (-1/16)*e
      exact h0 (by exact_mod_cast ko)
    have no2 : w i ≠ -1 := by
      intro he
      rw [he,F] at e
      have ko : (z:Qbar)=1 := by linear_combination (1/16)*e
      exact h1 (by exact_mod_cast ko)
    rcases hi with rfl|rfl
    · exact ⟨h.nz _,no1,no2⟩
    · exact ⟨inv_ne_zero (h.nz _),fun e => no1 (by simpa using congrArg Inv.inv e),
        fun e => no2 (by simpa using congrArg Inv.inv e)⟩

lemma integral (p : Nat.Primes) {x : PadicAlgCl p.val} (hx : F z x = 0) :
    0 ≤ padVal x := by
  have ci (n : ℤ) : ‖(n : PadicAlgCl p.val)‖ ≤ 1 := by
    simpa [VBound] using (JBound.intCast (p:=p.val) n).val
  have bound : ‖x‖ ≤ 1 := by
    by_contra! bad
    have rel : x^4 =
        ((-8*(1-2*z) : ℤ) : PadicAlgCl p.val)*x^3 +
        ((-18 : ℤ) : PadicAlgCl p.val)*x^2 + ((27:ℤ) : PadicAlgCl p.val) := by
      unfold F at hx
      push_cast
      linear_combination hx
    have n : ‖x^4‖ ≤ ‖x‖^3 := by
      rw [rel]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_))
        ((ci _).trans (one_le_pow₀ bad.le)))
      · rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_left (by positivity) (ci _)
      · rw [norm_mul,norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (ci _)).trans
          (pow_le_pow_right₀ bad.le (by decide))
    rw [norm_pow] at n
    exact (pow_lt_pow_right₀ bad (show 3 < (4:ℕ) by decide)).not_ge n
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg x) bound))
    (Real.log_natCast_nonneg _)

lemma Factored.sum (h : Factored z w) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) :
    ∑ i, padVal (σ (w i)) = 3*(if p.val=3 then 1 else 0) := by
  have nz (i) : ‖σ (w i)‖ ≠ 0 := (norm_pos_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))).ne'
  have e : ∏ i, σ (w i) = -((3:PadicAlgCl p.val)^3) := by
    rw [← map_prod,h.product,map_neg,map_ofNat]
    norm_num
  have v := ((VExact.prime (p:=p.val) Nat.prime_three).pow 3).padVal
  simp only [padVal,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_neg_distrib,
    ← Real.log_prod (fun i _ => nz i),← norm_prod,e,norm_neg]
  simpa only [padVal,div_eq_mul_inv,Nat.cast_ofNat] using v

lemma scaled (α : ℚ) (ha : 0 < (α:ℝ)) {x a : Qbar} (hx : x ≠ 0)
    (e : a^α.den=x^α.num.natAbs) {K : Type*} [NormedField K] (σ : Qbar →+* K) :
    ‖σ a‖ = ‖σ x‖^(α:ℝ) ∧ ‖σ (a/x)‖ = ‖σ x‖^((α:ℝ)-1) := by
  have hex : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hx)
  have v : ‖σ a‖ = ‖σ x‖^(α:ℝ) := by
    apply (pow_left_inj₀ (norm_nonneg _) (by positivity) α.den_pos.ne').mp
    rw [← norm_pow,← map_pow,e,map_pow,norm_pow,
        ← Real.rpow_mul_natCast hex.le,Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast α.den_pos.ne')]
    have hp : 0 ≤ α.num := Rat.num_nonneg.mpr (Rat.cast_pos.mp ha).le
    rw [← Int.natAbs_of_nonneg hp,Int.cast_natCast,Real.rpow_natCast,Int.natAbs_natCast]
  exact ⟨v,by rw [map_div₀,norm_div,v,Real.rpow_sub hex,Real.rpow_one]⟩



lemma Factored.pad (h : Factored z w) (α : ℚ) (ha : 0 < (α:ℝ)) (ha' : (α:ℝ) < 1)
    (a : Fin 4 → Qbar) (e : ∀ i, (a i)^α.den=(w i)^α.num.natAbs)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) (i : Fin 4) :
    let v := Shape.hex.padMin (σ (a i)) (σ (a i / w i))
    v = (2/3*((α:ℝ)-1)) * padVal (σ (w i)) ∧ v ≤ 0 := by
  have hp : 0 < ‖σ (w i)‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))
  obtain ⟨u,v⟩ := scaled α ha (h.nz i) (e i) σ
  have c : padVal (σ (a i)) = α * padVal (σ (w i)) := by
    rw [padVal,padVal,u,log_rpow hp]
    ring
  have d : padVal (σ (a i / w i)) = ((α:ℝ)-1) * padVal (σ (w i)) := by
    rw [padVal,padVal,v,log_rpow hp]
    ring
  have nz := integral p (h.map σ i)
  have low : ((α:ℝ)-1) * padVal (σ (w i)) ≤ α * padVal (σ (w i)) := by
    linarith only [nz]
  dsimp only
  rw [Shape.padMin,c,d,min_eq_right low,show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  refine ⟨by ring, ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) nz)

def Scores (w : Fin 4 → Qbar) (q : ℝ) (G : Nat.Primes → ℝ) : Prop :=
  ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
    ∃ d : Fin 4 → ℝ, (∀ i, Shape.hex.Local p q (σ (w i)) (d i)) ∧ 4 * G p ≤ ∑ i, d i

theorem bound (g : Global Shape.Local) (h : Factored z w) {U : ℕ} (hu : z.natAbs = U)
    (big : 2^90 ≤ U) {q cost : ℝ} (hq : 1 < q) {G : Nat.Primes → ℝ}
    (price : HasPrimeSum G cost) (localScores : Scores w q G) :
    cost ≤ log U / 6 + log 16 / 6 + 0.0001 + log 3 / 2 + max 0 (log 12 + budget q) := by
  classical
  have hx : 2^94 ≤ 16*(U:ℝ) := by
    have hu' : (2:ℝ)^90 ≤ U := by exact_mod_cast big
    linarith only [hu']
  have hu0 : 0 < (U:ℝ) := by linarith only [hx]
  obtain ⟨α,sel⟩ := choose hx
  obtain ⟨large,payment⟩ := paid hx sel
  obtain ⟨ω,hω⟩ := Shape.hex.exists_root Qbar
  have h0 : z ≠ 0 := by omega
  have h1 : z ≠ 1 := by omega
  obtain ⟨R,card,stable,avoid,mem⟩ := h.envelope h0 h1 ω
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq
    (w i ^ α.num.natAbs) α.den_pos
  have arg (i) : a i / (a i / w i) = w i := by
    have nz : a i ≠ 0 := by
      intro hn
      have t := ha i
      rw [hn,zero_pow α.den_pos.ne'] at t
      exact (pow_ne_zero _ (h.nz i)) t.symm
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ nz]
  have hs := price.sub (HasPrimeSum.three.const_mul ((1-(α:ℝ))/2))
  have cmp : primeSum (fun p => G p - (1-(α:ℝ))/2 * (if p.val=3 then 1 else 0)) ≤
      top (16*U) α + Shape.hex.delta +
        max 0 (log ((Shape.hex.n:ℝ)*R.card/2) + budget q) := by
    refine g .hex ω R a (fun i => a i / w i) q _ _ (fun _ => 0)
      hω stable avoid (fun i => by rw [arg];exact mem _) hq hs.fin HasPrimeSum.zero.fin
      ?_ ?_ (by rw [HasPrimeSum.zero.eq,add_zero];exact large)
    · intro i σ
      have eq : ‖(z:ℂ)‖ = (U:ℝ) := by rw [← hu];simp
      have root := h.map σ i
      unfold F at root
      have sp : Selected (16*‖(z:ℂ)‖) α := by rwa [eq]
      have k := arch root (by rwa [eq]) sp
      obtain ⟨u,v⟩ := scaled α sel.1 (h.nz i) (ha i) σ
      rw [u,v,show (Shape.hex.n : ℝ)=3 by norm_num [Shape.n],
          ← rpow_mul (norm_nonneg _),← rpow_mul (norm_nonneg _)]
      rwa [eq] at k
    · intro p σ
      obtain ⟨d,localD,total⟩ := localScores p σ
      have hp := h.pad α sel.1 sel.2.1 a ha p σ
      refine ⟨d,fun i => ⟨?_,(hp i).2⟩,?_⟩
      · rw [← map_div₀,arg]
        exact localD i
      · rw [Fintype.card_fin,Nat.cast_ofNat,Finset.sum_add_distrib]
        have corr : (∑ i, Shape.hex.padMin (σ (a i)) (σ (a i / w i))) =
            (2/3*((α:ℝ)-1)) * (3*(if p.val=3 then 1 else 0)) := by
          rw [← h.sum p σ,Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (hp i).1
        rw [corr]
        linarith only [total]
  rw [hs.eq,Shape.delta,show ((Shape.hex.e):ℝ) = 1 by norm_num [Shape.e],
      show (4:ℝ)-1^2=3 by norm_num,log_sqrt (by norm_num),
      show (Shape.hex.n:ℝ)=3 by norm_num [Shape.n]] at cmp
  have largeR : 0 < (R.card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,mem 0⟩)
  have card' : (R.card:ℝ) ≤ 8 := by exact_mod_cast card
  have le : log (3*R.card/2) + budget q ≤ log 12 + budget q :=
    add_le_add_left (log_le_log (by positivity) (by linarith)) _
  have cm := max_le_max (le_refl (0:ℝ)) le
  rw [log_mul (by norm_num) hu0.ne'] at payment
  unfold content at payment
  linarith only [payment,cmp,cm]

def rates (U T : ℕ) (evenBonus : ℝ) (addl : Nat.Primes → ℝ) (p : Nat.Primes) : ℝ :=
  0.59795/4 * U.factorization p.val + 0.23479/4 * T.factorization p.val +
    evenBonus/4 * (if p.val=2 then 1 else 0) + addl p - (if p.val=3 then 1 else 0)

theorem height (g : Global Shape.Local) (h : Factored z w) {U T : ℕ} (hu : z.natAbs = U)
    (big : 2^90 ≤ U) {q bonus extra : ℝ} (hq : 1 < q) {E : Nat.Primes → ℝ}
    (price : HasPrimeSum E extra) (localScores : Scores w q (rates U T bonus E)) :
    0.59795/4 * log U + 0.23479/4 * log T + bonus/4 * log 2 + extra - log 3 ≤
    log U / 6 + log 16 / 6 + 0.0001 + log 3 / 2 + max 0 (log 12 + budget q) := by
  have ps := (((((HasPrimeSum.factorization U).const_mul (0.59795/4)).add
    ((HasPrimeSum.factorization T).const_mul (0.23479/4))).add
      (HasPrimeSum.two.const_mul (bonus/4))).add price).sub HasPrimeSum.three
  exact bound g h hu big hq ps localScores

end
end QuarticGlobal
#print axioms QuarticGlobal.Factored.envelope
#print axioms QuarticGlobal.Factored.sum
#print axioms QuarticGlobal.Factored.pad
#print axioms QuarticGlobal.bound
#print axioms QuarticGlobal.height
