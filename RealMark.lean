import RealFinal
import SpectralW

/-! A fitted number-field chart is an actual admissible polynomial input.
Write the two first-row entries and the inverse of the first one over a
single primitive generator. The same triangular matrix works at every slot. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Polynomial
open OAI.NumberTheory.Transcendence.Arith
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {e : ℕ} {K : Type} [Field K] [NumberField K]

theorem mark_generator (K : Type) [Field K] [NumberField K] :
    ∃ z : K, ∀ u : K, ∃ P : ℚ[X], aeval z P = u := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ K
  have hr := (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic z)).mp hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
  refine ⟨z,fun u => ?_⟩
  exact (aeval z : ℚ[X] →ₐ[ℚ] K).mem_range.mp (by rw [hr]; trivial)

theorem mark_polynomials {a : K} (ha : a ≠ 0) (b : K) :
    ∃ (z : K) (Q : Quad ℚ[X]), aeval z Q.det = 1 ∧ aeval z Q.a = a ∧ aeval z Q.b = b := by
  obtain ⟨z,hz⟩ := mark_generator K
  obtain ⟨P,hp⟩ := hz a
  obtain ⟨R,hr⟩ := hz b
  obtain ⟨S,hs⟩ := hz a⁻¹
  refine ⟨z,⟨P,R,0,S⟩,?_,hp,hr⟩
  simp only [Quad.det,map_mul,hp,hs,mul_zero,sub_zero,mul_inv_cancel₀ ha]

theorem mark_chart {x y : K} {v : PPlace K p.val} {t : Test p}
    (h : Fits t (atPlace p v x) (atPlace p v y)) :
    Global366.Chart p (atPlace p v x) (atPlace p v y) t.f t.s
      (atPlace p v ((t.f.l:K)*x - t.f.k*y)) := by
  obtain ⟨A,hA⟩ := h.1
  have he : atPlace p v ((t.f.l:K)*x - t.f.k*y) = A := by
    rw [map_sub,map_mul,map_mul,map_intCast,map_intCast,← hA.2.2.1,← hA.2.2.2]
    linear_combination A * t.f.det_cast (K:=ℂ_[p])
  rw [he]
  exact hA

variable [IsGalois ℚ K]

theorem mark_input (σ : Fin e ≃ Fontaine.Branch p K) {x y : K} {v : PPlace K p.val}
    {t : Test p} (h : Fits t (atPlace p v x) (atPlace p v y)) (d : ℕ) :
    ∃ (I : Input (prism p) K σ d) (A : ℂ_[p]),
      Global366.Chart p (atPlace p v x) (atPlace p v y) t.f t.s A ∧
      ∀ i : Fin 8, aeval (I.generator i) (I.polynomials i).a = A ∧
        aeval (I.generator i) (I.polynomials i).b = A*t.s := by
  let a : K := (t.f.l:K)*x - t.f.k*y
  let b : K := (t.f.i:K)*y - t.f.j*x
  have ha : a ≠ 0 := h.ratio.1
  have hs : t.s = atPlace p v (b/a) := h.ratio.2
  obtain ⟨z,Q,hdet,h1,h2⟩ := mark_polynomials ha b
  have hdef : DefinedOver K (fun _ : Fin 8 => atPlace p v z) :=
    fun _ => ⟨(atPlace p v).toRingHom,z,rfl⟩
  have he : aeval (atPlace p v z) Q.det = 1 := by
    rw [aeval_algHom_apply,hdet,map_one]
  obtain ⟨I,hg,hq⟩ := input_exists (prism p) K σ _ hdef (fun _ => Q) (fun _ => he) d
  refine ⟨I,atPlace p v a,mark_chart h,fun i => ?_⟩
  rw [hg,hq,aeval_algHom_apply,aeval_algHom_apply,h1,h2,hs,← map_mul,mul_div_cancel₀ _ ha]
  exact ⟨rfl,rfl⟩

end
end Global366.RealLocal

#print axioms Global366.RealLocal.mark_generator
#print axioms Global366.RealLocal.mark_polynomials
#print axioms Global366.RealLocal.mark_chart
#check Global366.RealLocal.mark_input
#print axioms Global366.RealLocal.mark_input
