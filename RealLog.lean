import RealIntegrate

/-! Logarithmic contact values over the extension. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n e : ℕ} {q t : ℚ} {U V : F.A}

open NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {σ : Fin e ≃ Fontaine.Branch p K}
variable {ι : Type} [Fintype ι] (I : ι → Input F K σ d) (c : ℝ → ι) (w : ℝ)

theorem branch_low (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) :
    vol p (branchLow F K σ) = (e:ℝ)*Cprime p + disc p K/2*(12/5) := by
  have h : avg p (branchLow F K σ) = _ := avg_linear e (ord p (discr K : ℂ_[p])/2)
    (baseC_good p) (baseM_good p) (fun u _ => contact_change F K σ (low p u))
  rw [vol,disc,h,baseM_eq,← baseC_eq p]
  ring

theorem branch_high (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) (n : ℕ) :
    vol p (branchHigh F K σ n) =
      (n:ℝ)^2*((e:ℝ)*Fixed.localContact p + disc p K/2*Fixed.S) := by
  let m (u : ℝ) := mass p (fun i => (traceLevels p u i : ℝ))
  have hg : Good p m := good_const p (fun z => mass p (fun i => (z.2 i : ℝ)))
  have hm : avg p m = Fixed.S := trace_mass p
  have h : avg p (branchHigh F K σ n) = _ := avg_linear e
    (ord p (discr K : ℂ_[p])/2*(n:ℝ)^2) (powerC_good p n) hg (by
      intro u _
      unfold branchHigh powerC m
      rw [contact_change,add_right_inj,mul_assoc]
      congr 1
      unfold mass high
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring)
  rw [vol,disc,h,hm]
  linear_combination (e:ℝ) * powerC_eq p n

omit [IsGalois ℚ K] in
theorem degree_pos (σ : Fin e ≃ Fontaine.Branch p K) : 0 < (e:ℝ) := by
  have h : Nonempty (Fin e) := Nonempty.map σ.symm inferInstance
  exact_mod_cast Fin.pos_iff_nonempty.mpr h

end
end Global366.RealLocal

#print axioms Global366.RealLocal.branch_low
#print axioms Global366.RealLocal.branch_high
#print axioms Global366.RealLocal.degree_pos
