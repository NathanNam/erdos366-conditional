import PivotMean
import PivotDet

/-! Successive full lists, starting from divided matrices at all slots.
Each charge is the actual sum of infima for the normalized evaluated
matrix. The determinant valuation invariant is required only initially. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets PivotMean Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] {p : Nat.Primes}
    (P : ι → Point p A) (D : PivotMean.Data ι) (n : ℕ) (W : ι → A)
local notation "Mat" => Matrix (Fin (n+1)) (Fin (n+1)) A
local notation "MatK" => Matrix (Fin (n+1)) (Fin (n+1)) ℂ_[p]

def normalized (N : ι → Mat) (i : ι) : MatK :=
  ((P i).θ (W i) ^ n)⁻¹ • ((N i).map (P i).θ)

/-- At the reading slot i the common new factor is divided out. -/
def suffixStep (N : ι → Mat) (i j : ι) : Mat :=
  if j = i then N j else (P i).ξ • N j

def suffix (N : ι → Mat) : List ι → ℝ
  | [] => 0
  | i :: M =>
    D.discount i * listCost (normalized P n W N i) + suffix (suffixStep P n N i) M

omit [Fintype ι] in
theorem normalized_step (N : ι → Mat) {i j : ι} (hne : j ≠ i) :
    normalized P n W (suffixStep P n N i) j =
      (P j).θ (P i).ξ • normalized P n W N j := by
  ext a b
  simp only [normalized,suffixStep,ite_eq_right hne,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,map_mul]
  rw [mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem normalized_apply (N : ι → Mat) (i : ι) (u : Fin (n+1) → A) (l : Fin (n+1)) :
    (normalized P n W N i *ᵥ ((P i).θ ∘ u)) l =
      ((P i).θ (W i)^n)⁻¹ * (P i).θ ((N i *ᵥ u) l) := by
  simp only [normalized,mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,Function.comp_apply,map_sum,map_mul,mul_sum,mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem normalized_kernel (N : ι → Mat) (i : ι) (hdet : (normalized P n W N i).det ≠ 0)
    (u : Fin (n+1) → A) :
    (∀ l, (normalized P n W N i *ᵥ ((P i).θ ∘ u)) l = 0) ↔
      ∃ v : Fin (n+1) → A, u = (P i).ξ • v := by
  rw [← full_factor]
  constructor
  · intro h
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet (v := (P i).θ ∘ u) (funext h)
    exact fun l => congrFun hz l
  · intro h
    have hz : (P i).θ ∘ u = 0 := funext h
    simp [hz]

theorem suffix_invariant
    (hcontact : ∀ i j, i ≠ j → VExact p.val ((P i).θ (P j).ξ) (D.raw i j))
    (N : ι → Mat) (m : ι → ℝ)
    (hdet : ∀ i, VExact p.val (normalized P n W N i).det ((n+1:ℝ)*D.z m i)) (i j : ι) :
    VExact p.val (normalized P n W (suffixStep P n N i) j).det
      ((n+1:ℝ)*D.z (inc m i) j) := by
  have hz : D.z (inc m i) j = D.z m j + D.raw j i := by
    simp [Data.z,inc,mul_add,mul_ite,sum_add_distrib]
  rw [hz]
  by_cases h : j = i
  · subst j
    rw [D.diag,add_zero]
    simpa only [normalized,suffixStep,ite_true] using hdet i
  · rw [normalized_step P n W N h,Matrix.det_smul,Fintype.card_fin]
    have hh := ((hcontact j i h).pow (n+1)).mul (hdet j)
    rw [Nat.cast_add,Nat.cast_one] at hh
    rw [mul_add,add_comm (_ * _) (_ * _)]
    exact hh

omit [DecidableEq ι] in
theorem suffix_read (hw : ∀ i, (P i).θ (W i) ≠ 0)
    (N : ι → Mat) (m : ι → ℝ)
    (hdet : ∀ i, VExact p.val (normalized P n W N i).det ((n+1:ℝ)*D.z m i)) (i : ι) :
    (∀ l, IsLeast (listValues (normalized P n W N i) l)
      (sInf (listValues (normalized P n W N i) l))) ∧
    listCost (normalized P n W N i) = (n+1:ℝ) * D.z m i ∧
    ∀ u, (∀ l, (P i).θ ((N i *ᵥ u) l) = 0) ↔ ∃ v : Fin (n+1) → A, u = (P i).ξ • v := by
  obtain ⟨ha,hb⟩ := list_exact (hdet i)
  refine ⟨ha,hb,?_⟩
  intro u
  rw [← normalized_kernel P n W N i (hdet i).ne]
  simp only [normalized_apply,mul_eq_zero,inv_eq_zero,pow_ne_zero _ (hw i),false_or]

theorem suffix_eq (hw : ∀ i, (P i).θ (W i) ≠ 0)
    (hcontact : ∀ i j, i ≠ j → VExact p.val ((P i).θ (P j).ξ) (D.raw i j))
    (N : ι → Mat) (m : ι → ℝ)
    (hdet : ∀ i, VExact p.val (normalized P n W N i).det ((n+1:ℝ)*D.z m i)) (M : List ι) :
    suffix P D n W N M = D.full n m M := by
  induction M generalizing N m with
  | nil => rfl
  | cons i M ih =>
    rw [suffix,Data.full,(suffix_read P D n W hw N m hdet i).2.1,
      ih _ _ (suffix_invariant P D n W hcontact N m hdet i)]

end
end Global366.SymStep
open Global366.SymStep
#print axioms normalized_step
#print axioms normalized_apply
#print axioms normalized_kernel
#print axioms suffix_invariant
#print axioms suffix_read
#print axioms suffix_eq
