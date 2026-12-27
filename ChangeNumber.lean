import ChangeParam
import ChangeFrame
import ChangeBuild

/-! The number-field change-of-coefficients frame. The arithmetic labels
are the actual embeddings in the Beal prism. The enumeration is arbitrary
and affects neither the determinant square nor the parameter product. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets NumberField SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {e : ℕ} (F : Fontaine p) (K : Type) [Field K] [NumberField K]
  [IsGalois ℚ K] (σ : Fin e ≃ Fontaine.Branch p K)

omit [IsGalois ℚ K] in
theorem basis_det_sq :
    (Matrix.of fun g l : Fin e => σ g (Fontaine.arithBasis p K (σ l))).det ^ 2 =
       (discr K : ℂ_[p]) := by
  classical
  let U := Matrix.of fun τ υ : Fontaine.Branch p K => τ (Fontaine.arithBasis p K υ)
  change (U.submatrix σ σ).det ^ 2 = _
  rw [Matrix.det_submatrix_equiv_self]
  exact Fontaine.branch_det

omit [IsGalois ℚ K] in
theorem discr_exact (p : Nat.Primes) : VExact p.val (discr K : ℂ_[p])
    (ord p (discr K : ℂ_[p])) :=
  VExact.of_log (by exact_mod_cast discr_ne_zero K)

omit [IsGalois ℚ K] in
theorem basis_det_exact :
    VExact p.val (Matrix.of fun g l : Fin e => σ g (Fontaine.arithBasis p K (σ l))).det
      (ord p (discr K : ℂ_[p]) / 2) := by
  have ht := discr_exact K p
  rw [← basis_det_sq K σ] at ht
  have he := ht.of_pow (by decide)
  rw [basis_det_sq K σ,Nat.cast_ofNat] at he
  exact he

omit [IsGalois ℚ K] in
theorem parameter_exact (P : Prism p K) (s : ℕ) :
    VExact p.val (∏ g, P.ev (s,σ g) (P.coeta (s,σ g))) (ord p (discr K : ℂ_[p])) := by
  rw [Equiv.prod_comp σ (fun τ => P.ev (s,τ) (P.coeta (s,τ))),VExact,cofactor_product]
  exact discr_exact K p

def numberFrame : Frame F (actual F K).R e where
  up := actualIncl F K
  basis l := (actual F K).of (Fontaine.arithBasis p K (σ l))
  cover x := by
    obtain ⟨c,hc⟩ := actual_cover F K x
    refine ⟨fun l => c (σ l),?_⟩
    exact hc.trans (Equiv.sum_comp σ
      (fun l => (actual F K).of (Fontaine.arithBasis p K l) * actualIncl F K (c l))).symm
  branch s g := Point.branch (actual F K) (s,σ g)
  restrict s g a := actual_ev F K s (σ g) a
  U := Matrix.of fun g l => σ g (Fontaine.arithBasis p K (σ l))
  embed s g l := (actual F K).ev_of (s,σ g) (Fontaine.arithBasis p K (σ l))
  w s g := (actual F K).coeta (s,σ g)
  factor s g := (actual_xi F K s).trans ((actual F K).coeta_mul (s,σ g)).symm
  D := ord p (discr K : ℂ_[p])
  det := basis_det_exact K σ
  product := parameter_exact K σ (actual F K)

theorem numberFrame_mix (s j : ℕ) :
    VExact p.val ((numberFrame F K σ).mix s j).det
      (((j:ℝ)+1/2)*ord p (discr K : ℂ_[p])) :=
  (numberFrame F K σ).mix_det s j

theorem numberFrame_log (s j : ℕ) :
    -Real.log ‖((numberFrame F K σ).mix s j).det‖ =
      ((j:ℝ)+1/2) * -Real.log ‖(discr K : ℂ_[p])‖ := by
  have hp := (Real.log_pos (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt)).ne'
  have h := (numberFrame_mix F K σ s j).log_eq
  rw [ord,← mul_div_assoc] at h
  exact (div_left_inj' hp).mp h

end
end Global366.Change
#print axioms Global366.Change.basis_det_sq
#print axioms Global366.Change.parameter_exact
#print axioms Global366.Change.numberFrame
#print axioms Global366.Change.numberFrame_mix
#print axioms Global366.Change.numberFrame_log

