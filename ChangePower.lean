import ChangeImage
import PivotFixed

/-! Integral adjugate columns isolate one row of a full matrix at each
slot. The symmetric powers need no new independence hypothesis. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {p : Nat.Primes} {κ : Type} {m : ℕ} (F : Fontaine p) (slot : κ → ℕ)

def matrixRows (M : κ → Matrix (Fin m) (Fin m) F.A) (den : κ → F.A)
    (hd : ∀ i, F.atShift (slot i) (den i) ≠ 0) : Rows F (κ × Fin m) m where
  slot i := slot i.1
  row i := M i.1 i.2
  den i := den i.1
  hn i := hd i.1

theorem matrix_independent (M : κ → Matrix (Fin m) (Fin m) F.A) (den : κ → F.A)
    (hd : ∀ i, F.atShift (slot i) (den i) ≠ 0) (hs : Function.Injective slot)
    (hm : ∀ i, F.atShift (slot i) (M i).det ≠ 0) :
    (matrixRows F slot M den hd).Independent := by
  rintro ⟨i,r⟩
  let v := fun t => (M i).adjugate t r
  have he (l : Fin m) : dot (M i l) v = if l = r then (M i).det else 0 := by
    change (M i * (M i).adjugate) l r = _
    rw [Matrix.mul_adjugate,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split <;> simp
  refine ⟨v,?_,?_⟩
  · change F.atShift (slot i) (dot (M i r) v) ≠ 0
    rw [he,ite_eq_left rfl]
    exact hm i
  · rintro ⟨j,l⟩ hne heq
    have hji : j = i := hs heq
    subst j
    have hl : l ≠ r := fun e => hne (Prod.ext rfl e)
    exact (he l).trans (ite_eq_right hl)

def powerRows (n : ℕ) (T : κ → Quad F.A) (den : κ → F.A)
    (hd : ∀ i, F.atShift (slot i) (den i) ≠ 0) : Rows F (κ × Fin (n+1)) (n+1) :=
  matrixRows F slot (powers n T) (fun i => den i ^ n)
    (fun i => by rw [map_pow]; exact pow_ne_zero _ (hd i))

theorem power_independent (n : ℕ) (T : κ → Quad F.A) (den : κ → F.A)
    (hd : ∀ i, F.atShift (slot i) (den i) ≠ 0) (hs : Function.Injective slot)
    (hm : ∀ i, F.atShift (slot i) (T i).det ≠ 0) :
    (powerRows F slot n T den hd).Independent := by
  apply matrix_independent F slot _ _ _ hs
  intro i
  rw [powers,powerMatrix_det,map_pow]
  exact pow_ne_zero _ (hm i)

variable {F} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ} {U : F.A}

def modelRows (X : Model F s Q d) (hU : RationalShift F q U) (n : ℕ) :
    Rows F (Fin 8 × Fin (n+1)) (n+1) :=
  powerRows F Fin.val n (shifted F X.T U) (denominators F X.V U) (X.den_ne hU)

theorem model_independent (X : Model F s Q d) (hU : RationalShift F q U) (n : ℕ) :
    (modelRows X hU n).Independent := by
  apply power_independent F Fin.val n _ _ _ Fin.val_injective
  intro i
  change F.atShift i.val ((X.T i).scale (U^2)).det ≠ 0
  rw [Quad.det_scale,map_mul,map_pow,(X.correct i).residue]
  exact mul_ne_zero (pow_ne_zero _ (X.correct i).nonzero) (pow_ne_zero _ (hU.2 i.val).ne)

end
end Global366.Change
#print axioms Global366.Change.matrix_independent
#print axioms Global366.Change.power_independent
#print axioms Global366.Change.model_independent
