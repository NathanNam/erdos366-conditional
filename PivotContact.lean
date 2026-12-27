import PivotCounts
import Transport
import PivotDet

/-! For the first m shifts of the Fontaine ring, the discounted
matrix is symmetric and the off-diagonal entries are the actual
valuations of the other-slot parameters. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset PivotMean Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem price {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1/x * min 1 (x/y) = min (1/x) (1/y) := by
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one,
    show 1/x * (x/y) = 1/y by field_simp]

def fontaineData (p : Nat.Primes) (m : ℕ) : Data (Fin m) where
  discount i := 1/(p.val:ℝ)^i.val
  raw i j := if i = j then 0 else min 1 ((p.val:ℝ)^i.val/(p.val:ℝ)^j.val)
  discount_nonneg i := by positivity
  raw_nonneg i j := by split <;> positivity
  diag i := by simp
  symmetry i j := by
    have hp := (zero_lt_one.trans (Read366.pgt p))
    by_cases h : i = j
    · subst j
      rfl
    rw [ite_eq_right h,ite_eq_right (Ne.symm h),price (pow_pos hp _) (pow_pos hp _),
      price (pow_pos hp _) (pow_pos hp _),min_comm]

variable {p : Nat.Primes} {m : ℕ}

theorem fontaine_discount (p : Nat.Primes) {i j : Fin m} (hne : i ≠ j) :
    (fontaineData p m).contact i j = min (1/(p.val:ℝ)^i.val) (1/(p.val:ℝ)^j.val) := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  simp only [Data.contact,fontaineData,ite_eq_right hne]
  exact price (pow_pos hp _) (pow_pos hp _)

theorem fontaine_contact (F : Fontaine p) {i j : Fin m} (hne : i ≠ j) :
    VExact p.val ((Point.base F i).θ (F.ξ j)) ((fontaineData p m).raw i j) := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  have hj := (pow_pos hp j.val).ne'
  simp only [fontaineData,ite_eq_right hne]
  apply Read366.contact F j i (div_mul_cancel₀ _ hj).symm
  intro he
  exact hne (Fin.ext ((pow_right_strictMono₀ (Read366.pgt p)).injective ((div_eq_one_iff_eq hj).mp he)))

theorem fontaine_z (p : Nat.Primes) (a : Fin m → ℝ) (i : Fin m) :
    (fontaineData p m).z a i =
      ∑ j ∈ univ.erase i, min 1 ((p.val:ℝ)^i.val/(p.val:ℝ)^j.val) * a j := by
  rw [Data.z_other]
  apply sum_congr rfl
  intro j hj
  simp only [fontaineData,ite_eq_right (Ne.symm (mem_erase.mp hj).1)]

theorem fontaine_other (F : Fontaine p) (i : Fin m) (n : ℕ) (a : Fin m → ℕ) (u : F.Aˣ) :
    VExact p.val ((Point.base F i).θ ((u:F.A) *
      ∏ j ∈ univ.erase i, F.ξ j ^ ((n+1)*a j)))
      ((n+1:ℝ) * (fontaineData p m).z (fun j => a j) i) := by
  rw [Data.z_other]
  exact other_exact (Point.base F i) n _ u (fun j : Fin m => F.ξ j) a
    ((fontaineData p m).raw i) (fun _ hj => fontaine_contact F (Ne.symm (mem_erase.mp hj).1))

/-- For a full list at a Fontaine slot, the discounted sum of the
attained minimum readings agrees with the scalar contact increment.
The row divisions and determinant congruence are explicit inputs. -/
theorem fontaine_full (F : Fontaine p) (i : Fin m) (a : Fin m → ℕ) (u : F.Aˣ)
    {n : ℕ} {M N : Matrix (Fin (n+1)) (Fin (n+1)) F.A} {k : Fin (n+1) → ℕ}
    (hrow : ∀ j l, M j l = (F.ξ i)^(k j) * N j l)
    (hd : (F.ξ i)^((∑ j, k j)+1) ∣ M.det -
      (F.ξ i)^(∑ j, k j) * ((u:F.A) * ∏ j ∈ univ.erase i, F.ξ j ^ ((n+1)*a j))) :
    (∀ j, IsLeast (integralValues (Point.base F i) N j)
      (sInf (integralValues (Point.base F i) N j))) ∧
    (fontaineData p m).discount i * (∑ j, sInf (integralValues (Point.base F i) N j)) =
      (n+1:ℝ) * ((fontaineData p m).C (inc (fun j => a j) i) -
        (fontaineData p m).C (fun j => a j)) ∧
    ∀ w, (∀ j, (F.ξ i)^(k j+1) ∣ (M *ᵥ w) j) ↔
      ∃ v : Fin (n+1) → F.A, w = F.ξ i • v := by
  obtain ⟨hle,hs,hk⟩ := full_minima (P := Point.base F i) (M := M) (N := N) (k := k)
    (univ.erase i) u (fun j : Fin m => F.ξ j) a ((fontaineData p m).raw i)
    (fun _ hj => fontaine_contact F (Ne.symm (mem_erase.mp hj).1)) hrow hd
  refine ⟨hle,?_,hk⟩
  rw [hs,Data.C_inc,add_sub_cancel_left,Data.z_other,mul_left_comm]

end
end Global366.SymStep
open Global366.SymStep
#print axioms fontaine_discount
#print axioms fontaine_contact
#print axioms fontaine_z
#print axioms fontaine_other
#print axioms fontaine_full
