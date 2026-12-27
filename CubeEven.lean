import CubeLocal

/- The short order-three flag at p=2 admits a larger test than the
   generic scaled ordinary-prime benchmark. -/
namespace CubePair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open QuarticGlobal
noncomputable section
set_option autoImplicit false

theorem even3 {z : ℤ} {w : Fin 4 → Qbar} (h : Factored z w) (h0 : z ≠ 0)
    (p : Nat.Primes) (hp : p.val=2) (σ : Qbar →+* PadicAlgCl p.val)
    (e : z.natAbs.factorization p.val=3) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (σ (w i)) (d i)) ∧ 1.8 ≤ ∑ i, d i := by
  obtain ⟨C,hc,eq,prod⟩ := h.flag_two σ hp true h0
  simp only [zflag,ite_true,e,Nat.cast_ofNat] at hc
  have gain : (0.45:ℝ) ≤ score q (hex.weightLog true) 1.14 0.5 := by
    simp [q,score,weightLog]
    beal_num
  refine ⟨fun _ => 0.45,?_,by norm_num⟩
  intro i
  have nn : σ (w i) - ε true ≠ 0 :=
    fun hm => prod.ne (Finset.prod_eq_zero (Finset.mem_univ i) hm)
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) nn
  have jet := (HarmonicTwo.jet (e:=3) hp le_rfl (eps_jet p true) hc (eq i) ha).1 rfl
  refine Local.active true 1.14 0.5 jet ?_ ?_ ?_ (by norm_num) (by norm_num) ?_
  · norm_num [vd,wild,n,hp]
  · norm_num [depth,vf,vd,wild,n,hp]
  · norm_num [depth,vf,vd,wild,n,hp]
  · simpa [vf,vd,wild,n,hp] using gain

end
end CubePair
#print axioms CubePair.even3
