import Heights93
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree

/-!
# Irreducibility for the eight roots

Write A = b+1. A monic integral divisor of positive degree has constant
term of absolute value between 1 and 729. Thus some complex root z of
the divisor has norm at least 1. Its distinct conjugate is also a root.
The elementary bounds in Heights93 give ‖z‖² ≥ A/32 and 64 A ‖w‖⁶ ≥ 1
for every root w. In degree at most four this forces the constant term
to have absolute value greater than 729. Gauss's lemma concludes.
-/

open Polynomial Weighted93
open scoped ComplexConjugate
noncomputable section
namespace Orbit93

def P (b : ℤ) : ℤ[X] := (X^4 + 18 * X^2 - 27)^2 + C (64*b) * X^6

theorem monic_P (b : ℤ) : (P b).Monic := by
  unfold P
  monicity!

theorem degree_P (b : ℤ) : (P b).natDegree = 8 := by
  unfold P
  compute_degree!

theorem coeff_zero_P (b : ℤ) : (P b).coeff 0 = 729 := by
  rw [coeff_zero_eq_eval_zero]
  norm_num [P]

theorem eval_P {b : ℤ} {z : ℂ} (h : ((P b).map (Int.castRingHom ℂ)).IsRoot z) :
    (z^4 + 18*z^2 - 27)^2 + 64*(b:ℂ)*z^6 = 0 := by
  simpa [P, IsRoot.def] using h

theorem big {b : ℤ} (hb : 2^60 - 1 ≤ b) : Y ≤ (b:ℝ) + 1 := by
  unfold Y
  exact_mod_cast (show (2 : ℤ)^60 ≤ b+1 by linarith)

theorem root_radius {b : ℤ} (hb : 2^60 - 1 ≤ b) {z : ℂ}
    (h : ((P b).map (Int.castRingHom ℂ)).IsRoot z) :
    Radius ((b:ℝ)+1) (‖z‖^2) := by
  have he := eval_P h
  have h0 : z ≠ 0 := by
    rintro rfl
    norm_num at he
  have hc : ‖(-64 * ((b:ℂ)+1))‖ = 64*((b:ℝ)+1) := by
    have hpos := ypos.trans_le (big hb)
    rw [norm_mul, norm_neg, ← Complex.ofReal_intCast b, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    norm_num
  rw [← norm_pow]
  apply radius_of_root (pow_ne_zero 2 h0) hc
  linear_combination he

theorem root_nonreal {b : ℤ} (hb : 2^60 - 1 ≤ b) {z : ℂ}
    (h : ((P b).map (Int.castRingHom ℂ)).IsRoot z) :
    conj z ≠ z := by
  intro hc
  have he := eval_P h
  set x := z.re
  have hx : (x:ℂ) = z := Complex.conj_eq_iff_re.mp hc
  have e : (x^4 + 18*x^2 - 27)^2 + 64*(b:ℝ)*x^6 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hx]
    exact he
  have hb0 : 0 < b := by linarith
  by_cases h0 : x = 0
  · rw [h0] at e
    norm_num at e
  have hpos : 0 < 64*(b:ℝ)*x^6 := by positivity
  linarith only [e, hpos, sq_nonneg (x^4 + 18*x^2 - 27)]

private theorem conj_mem {f : ℤ[X]} {z : ℂ} (hf : f.Monic)
    (h : z ∈ (f.map (Int.castRingHom ℂ)).roots) :
    conj z ∈ (f.map (Int.castRingHom ℂ)).roots := by
  rw [mem_roots (hf.map _).ne_zero] at h ⊢
  have hc := h.map (f := starRingEnd ℂ)
  rw [Polynomial.map_map, RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)] at hc
  exact hc

private theorem large_in {s : Multiset ℂ} (hs : 0 < s.card) (hp : 1 ≤ ‖s.prod‖) :
    ∃ z ∈ s, 1 ≤ ‖z‖ := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons z s ih =>
    rw [Multiset.prod_cons,norm_mul] at hp
    rcases le_or_gt 1 ‖z‖ with hz|hz
    · exact ⟨z, by simp, hz⟩
    have h1 : 1 < ‖s.prod‖ := by
      by_contra! h
      exact (hp.trans (mul_le_of_le_one_right (norm_nonneg z) h)).not_gt hz
    have h2 : 0 < s.card := by
      by_contra! h
      have h0 : s = 0 := by simpa using h
      simp [h0] at h1
    obtain ⟨w,hw,hn⟩ := ih h2 h1.le
    exact ⟨w,Multiset.mem_cons_of_mem hw,hn⟩

private theorem min_radius {A : ℝ} (hA : Y ≤ A) {z : ℂ}
    (h : Radius A (‖z‖^2)) : 1 ≤ 64*A*‖z‖^6 := by
  rw [show ‖z‖^6 = (‖z‖^2)^3 by ring]
  rcases le_or_gt (‖z‖^2) 1 with hl|hl
  · exact (small hA h hl).2
  · exact one_le_mul_of_one_le_of_one_le (by linarith [bigY]) (one_le_pow₀ hl.le)

private theorem large_radius {A : ℝ} (hA : Y ≤ A) {z : ℂ}
    (h : Radius A (‖z‖^2)) (hz : 1 ≤ ‖z‖) : A/32 ≤ ‖z‖^2 := by
  apply (large hA h ?_).1
  by_contra! hle
  have h1 := (small hA h hle).1
  have h2 : 1 ≤ (‖z‖^2)^3 := one_le_pow₀ (one_le_pow₀ hz)
  linarith only [bigY, (le_div_iff₀ ypos).mp (h2.trans h1)]

private theorem min_prod {A : ℝ} (hA : Y ≤ A) {s : Multiset ℂ}
    (h : ∀ z ∈ s, Radius A (‖z‖^2)) : 1 ≤ (64*A)^s.card*‖s.prod‖^6 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hm := min_radius hA (h z (by simp))
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.card_cons, Multiset.prod_cons,norm_mul,pow_succ]
    convert one_le_mul_of_one_le_of_one_le hm hs using 1
    ring

private theorem product_too_large {A t r : ℝ} (hA : Y ≤ A)
    (ht : A/32 ≤ t) (hr : 0 ≤ r) (hmin : 1 ≤ (64*A)^2*r^6)
    (hmax : t*r ≤ 729) : False := by
  have ha : 10^18 ≤ A := bigY.trans hA
  have ha0 : 0 < A := by linarith only [ha]
  have bound : A * r ≤ 32*729 := by
    linarith only [hmax, mul_le_mul_of_nonneg_right ht hr]
  have high : A^4 ≤ 64^2*(32*729)^6 := by
    calc
      A^4 ≤ ((64*A)^2*r^6)*A^4 := le_mul_of_one_le_left (by positivity) hmin
      _ = 64^2*(A*r)^6 := by ring
      _ ≤ 64^2*(32*729)^6 := by gcongr
  have low : ((10:ℝ)^18)^4 ≤ A^4 := by gcongr
  exact (show 64^2*(32*729)^6 < ((10:ℝ)^18)^4 by norm_num).not_ge (low.trans high)

private theorem constant_bounds {b : ℤ} {f : ℤ[X]} (hf : f.Monic) (hd : f ∣ P b) :
    1 ≤ ‖(f.map (Int.castRingHom ℂ)).roots.prod‖ ∧
    ‖(f.map (Int.castRingHom ℂ)).roots.prod‖ ≤ 729 := by
  have hc : f.coeff 0 ∣ 729 := by
    rw [← coeff_zero_P b, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
    exact map_dvd (evalRingHom 0) hd
  have h0 : f.coeff 0 ≠ 0 := by
    intro h
    norm_num [h] at hc
  have hlo := Int.one_le_abs h0
  have hhi := Int.natAbs_le_of_dvd_ne_zero hc (by decide)
  have hi : |f.coeff 0| ≤ 729 := by
    simpa using (Int.ofNat_le.mpr hhi)
  have hh := congrArg norm ((IsAlgClosed.splits (f.map (Int.castRingHom ℂ))).coeff_zero_eq_prod_roots_of_monic
    (hf.map _))
  simp [norm_pow] at hh
  rw [← hh]
  exact_mod_cast And.intro hlo hi

/-- Every proper monic factorization would yield a factor of degree at most
four. A large conjugate pair makes that factor's constant term too large. -/
theorem irreducible_P (b : ℤ) (hb : 2^60 - 1 ≤ b) : Irreducible (P b) := by
  have h1 : P b ≠ 1 := by
    intro eq
    have := degree_P b
    simp [eq] at this
  rw [(monic_P b).irreducible_iff_lt_natDegree_lt h1]
  intro f hf hd hdiv
  rw [Finset.mem_Ioc, degree_P] at hd
  let s := (f.map (Int.castRingHom ℂ)).roots
  have hc : s.card = f.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (hf.natDegree_map _)
  have roots_P : ∀ z ∈ s, ((P b).map (Int.castRingHom ℂ)).IsRoot z :=
    fun _ hz => ((mem_roots (hf.map _).ne_zero).mp hz).dvd (Polynomial.map_dvd _ hdiv)
  obtain ⟨hlo,hhi⟩ := constant_bounds hf hdiv
  obtain ⟨z,hz,hzbig⟩ := large_in (s := s) (by omega) hlo
  have hA := big hb
  have ht := large_radius hA (root_radius hb (roots_P z hz)) hzbig
  have hne := root_nonreal hb (roots_P z hz)
  obtain ⟨u,hu⟩ := Multiset.exists_cons_of_mem hz
  have hcz : conj z ∈ s := conj_mem hf hz
  rw [hu, Multiset.mem_cons] at hcz
  obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem (hcz.resolve_left hne)
  have size : r.card ≤ 2 := by
    rw [hu,hr,Multiset.card_cons,Multiset.card_cons] at hc
    omega
  have hmin := min_prod (s := r) hA (by
    intro w hw
    apply root_radius hb
    apply roots_P
    rw [hu,hr]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hw))
  have smallprod : 1 ≤ (64*((b:ℝ)+1))^2 * ‖r.prod‖^6 :=
    hmin.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith [bigY]) size) (by positivity))
  change ‖s.prod‖ ≤ 729 at hhi
  rw [hu,hr,Multiset.prod_cons,Multiset.prod_cons,norm_mul,norm_mul,Complex.norm_conj,
    ← mul_assoc, ← sq] at hhi
  exact product_too_large hA ht (norm_nonneg _) smallprod hhi

theorem irreducible_Q (b : ℤ) (hb : 2^60 - 1 ≤ b) :
    Irreducible ((P b).map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_P b).isPrimitive).mp (irreducible_P b hb)

end Orbit93
end
