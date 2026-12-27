import QuarticPlaces

/- A pair of quartics with algebraic coefficients of opposite sign. -/
namespace OcticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape Real
noncomputable section
set_option autoImplicit false

def F {K : Type*} [Field K] (X x : K) := x^4 - 8*X*x^3 + 18*x^2 - 27

def Factored (X : Qbar) (w : Fin 4 → Qbar) : Prop :=
  ∀ x : Qbar, ∏ i, (x-w i) = F X x

def pair (w v : Fin 4 → Qbar) (i : Bool × Fin 4) := if i.1 then w i.2 else v i.2

def Scores (w v : Fin 4 → Qbar) (q : ℝ) (G : Nat.Primes → ℝ) : Prop :=
  ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
    ∃ d : Bool × Fin 4 → ℝ,
      (∀ i, Shape.hex.Local p q (σ (pair w v i)) (d i)) ∧ 8 * G p ≤ ∑ i, d i

variable {X : Qbar} {w v : Fin 4 → Qbar} {p : Nat.Primes} {B : ℤ}

lemma Factored.root (h : Factored X w) (i : Fin 4) : F X (w i) = 0 := by
  rw [← h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma Factored.map {K : Type*} [Field K] (h : Factored X w)
    (σ : Qbar →+* K) (i : Fin 4) : F (σ X) (σ (w i)) = 0 := by
  simpa [F,map_ofNat] using congrArg σ (h.root i)

lemma Factored.nz (h : Factored X w) (i : Fin 4) : w i ≠ 0 := by
  intro hz
  have e := h.root i
  rw [hz] at e
  norm_num [F] at e

lemma Factored.product (h : Factored X w) : ∏ i, w i = -27 := by
  have e := h 0
  simp only [Fin.prod_univ_four,zero_sub,F] at e
  rw [Fin.prod_univ_four]
  linear_combination e

lemma Factored.map_int {K : Type*} [Field K] (h : Factored X w)
    (σ : Qbar →+* K) (u : ℤ) :
    ∏ i, ((u:K)-σ (w i)) = F (σ X) (u:K) := by
  simpa [F,map_ofNat] using congrArg σ (h (u:Qbar))

lemma Factored.eq_flag (h : Factored X w) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (i : Fin 4) :
    (σ (w i)-ε b)*(σ (w i)+3*ε b)^3 = 8*(σ X+ε b)*(σ (w i))^3 := by
  have r := h.map σ i
  unfold F at r
  cases b <;> simp [ε] <;> linear_combination r

lemma Factored.prod_flag (h : Factored X w) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) :
    (∏ i, (σ (w i)-ε b)) = -(ε b)*(8*(σ X+ε b)) := by
  have r := h.map_int σ (ε b)
  rw [Fin.prod_univ_four] at r ⊢
  cases b <;> simp [F,ε] at r ⊢ <;> linear_combination r

lemma Factored.exact_flag (h : Factored X w) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) {e : ℝ} (hc : VExact p.val (8*(σ X+ε b)) e) :
    VExact p.val (∏ i, (σ (w i)-ε b)) e := by
  rw [h.prod_flag σ b]
  simpa only [zero_add] using (QuarticGlobal.eps_jet p b).val.neg.mul hc

lemma Factored.sum (h : Factored X w) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) :
    ∑ i, padVal (σ (w i)) = 3*(if p.val=3 then 1 else 0) := by
  apply QuarticGlobal.sum4
  rw [← map_prod,h.product,map_neg,map_ofNat]
  have eq := ((VExact.prime (p:=p.val) Nat.prime_three).pow 3).neg
  norm_num only [Nat.cast_ofNat,show (3:PadicAlgCl p.val)^3=27 by norm_num] at eq
  exact eq

lemma map_sq {K : Type*} [Field K] (σ : Qbar →+* K) (hx : X^2=(B:Qbar)) :
    (σ X)^2 = (B:K) := by rw [← map_pow,hx,map_intCast]

lemma integral (p : Nat.Primes) {x t : PadicAlgCl p.val}
    (ht : F x t = 0) (hx : x^2=(B:PadicAlgCl p.val)) : 0 ≤ padVal t := by
  have ci (n : ℤ) : ‖(n : PadicAlgCl p.val)‖ ≤ 1 := by
    simpa [VBound] using (JBound.intCast (p:=p.val) n).val
  have xi : ‖x‖ ≤ 1 := by
    have x2 := ci B
    rw [← hx,norm_pow] at x2
    nlinarith
  have bound : ‖t‖ ≤ 1 := by
    by_contra! bad
    have rel : t^4 =
        ((8 : ℤ) : PadicAlgCl p.val)*x*t^3 +
        ((-18 : ℤ) : PadicAlgCl p.val)*t^2 + ((27:ℤ) : PadicAlgCl p.val) := by
      unfold F at ht
      push_cast
      linear_combination ht
    have n : ‖t^4‖ ≤ ‖t‖^3 := by
      rw [rel]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_))
        ((ci _).trans (one_le_pow₀ bad.le)))
      · rw [norm_mul,norm_pow,norm_mul]
        exact mul_le_of_le_one_left (by positivity)
          ((mul_le_of_le_one_right (by positivity) xi).trans (ci _))
      · rw [norm_mul,norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (ci _)).trans
          (pow_le_pow_right₀ bad.le (by decide))
    rw [norm_pow] at n
    exact (pow_lt_pow_right₀ bad (show 3 < (4:ℕ) by decide)).not_ge n
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg t) bound))
    (Real.log_natCast_nonneg _)

lemma Factored.unit (h : Factored X w) (σ : Qbar →+* PadicAlgCl p.val)
    (hp : p.val ≠ 3) (hx : X^2=(B:Qbar)) (i : Fin 4) :
    VExact p.val (σ (w i)) 0 := by
  have le (j) (_ : j ∈ Finset.univ) : 0 ≤ padVal (σ (w j)) :=
    integral p (h.map σ j) (map_sq σ hx)
  have e := Finset.single_le_sum le (Finset.mem_univ i)
  rw [h.sum p σ,ite_eq_right hp,mul_zero] at e
  have u := vExact_padVal ((map_ne_zero_iff σ σ.injective).mpr (h.nz i))
  rwa [le_antisymm e (le i (Finset.mem_univ _))] at u

end
end OcticGlobal
#print axioms OcticGlobal.Factored.map
#print axioms OcticGlobal.Factored.exact_flag
#print axioms OcticGlobal.Factored.sum
#print axioms OcticGlobal.Factored.unit

