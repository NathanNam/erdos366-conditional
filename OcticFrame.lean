import OcticBase

/- Conjugates and finite content for the two quartics together. -/
namespace OcticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {X : Qbar} {w v : Fin 4 → Qbar} {B : ℤ}

lemma pair_nz (h : Factored X w) (h' : Factored (-X) v) (i : Bool × Fin 4) :
    pair w v i ≠ 0 := by
  rcases i with ⟨_ | _,i⟩
  · exact h'.nz i
  · exact h.nz i

lemma pair_root {K : Type*} [Field K] (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (σ : Qbar →+* K) (i : Bool × Fin 4) :
    ∃ Y : K, Y^2=(B:K) ∧ F Y (σ (pair w v i)) = 0 := by
  rcases i with ⟨_ | _,i⟩
  · exact ⟨σ (-X),map_sq σ (by rwa [neg_sq]),h'.map σ i⟩
  · exact ⟨σ X,map_sq σ hx,h.map σ i⟩

lemma envelope (h : Factored X w) (h' : Factored (-X) v) (hx : X^2=(B:Qbar))
    (h1 : B ≠ 1) (ω : Qbar) :
    ∃ R : Finset Qbar, R.card ≤ 16 ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧ (∀ i, pair w v i ∈ R) := by
  classical
  let t := pair w v
  let R := Finset.univ.image t ∪ Finset.univ.image (fun i => (t i)⁻¹)
  have rep (u : Qbar) (hu : u ∈ R) : ∃ i, u=t i ∨ u=(t i)⁻¹ := by
    rcases Finset.mem_union.mp hu with hu|hu
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨i,.inl rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨i,.inr rfl⟩
  have present (i) : t i ∈ R ∧ (t i)⁻¹ ∈ R :=
    ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),
     Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩
  have perm (σ : Qbar →+* Qbar) (i) : ∃ j, σ (t i)=t j := by
    obtain ⟨Y,sy,ry⟩ := pair_root h h' hx σ i
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sy.trans hx.symm) with eq|eq
    · rw [eq] at ry
      obtain ⟨j,_,a⟩ := Finset.prod_eq_zero_iff.mp ((h _).trans ry)
      exact ⟨(true,j),sub_eq_zero.mp a⟩
    · rw [eq] at ry
      obtain ⟨j,_,a⟩ := Finset.prod_eq_zero_iff.mp ((h' _).trans ry)
      exact ⟨(false,j),sub_eq_zero.mp a⟩
  refine ⟨R,?_,?_,?_,fun i => (present i).1⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
      Finset.card_image_le Finset.card_image_le).trans (by simp))
  · intro u hu σ
    obtain ⟨i,hi⟩ := rep u hu
    obtain ⟨j,eq⟩ := perm σ i
    rcases hi with rfl|rfl
    · rw [eq]
      exact ⟨fun _ => (present j).1,fun _ => (present j).2⟩
    · rw [map_inv₀,eq,inv_inv]
      exact ⟨fun _ => (present j).2,fun _ => (present j).1⟩
  · intro u hu
    obtain ⟨i,hi⟩ := rep u hu
    obtain ⟨Y,sy,ry⟩ := pair_root h h' hx (RingHom.id Qbar) i
    change F Y (t i) = 0 at ry
    have n1 : (B:Qbar) ≠ 1 := by exact_mod_cast h1
    have no1 : t i ≠ 1 := by
      intro he
      rw [he,F] at ry
      have eq : Y = -1 := by linear_combination (-1/8)*ry
      rw [eq] at sy
      exact n1 (by simpa using sy.symm)
    have no2 : t i ≠ -1 := by
      intro he
      rw [he,F] at ry
      have eq : Y = 1 := by linear_combination (1/8)*ry
      rw [eq] at sy
      exact n1 (by simpa using sy.symm)
    rcases hi with rfl|rfl
    · exact ⟨pair_nz h h' _,no1,no2⟩
    · exact ⟨inv_ne_zero (pair_nz h h' _),fun e => no1 (by simpa using congrArg Inv.inv e),
        fun e => no2 (by simpa using congrArg Inv.inv e)⟩

lemma pair_sum (h : Factored X w) (h' : Factored (-X) v)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) :
    ∑ i, padVal (σ (pair w v i)) = 6*(if p.val=3 then 1 else 0) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change ∑ i, padVal (σ (w i)) + ∑ i, padVal (σ (v i)) = _
  rw [h.sum,h'.sum]
  ring

lemma pad (h : Factored X w) (h' : Factored (-X) v) (hx : X^2=(B:Qbar))
    (α : ℚ) (ha : 0 < (α:ℝ)) (ha' : (α:ℝ) < 1)
    (a : Bool × Fin 4 → Qbar) (e : ∀ i, (a i)^α.den=(pair w v i)^α.num.natAbs)
    (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val) (i : Bool × Fin 4) :
    let v' := Shape.hex.padMin (σ (a i)) (σ (a i / pair w v i))
    v' = (2/3*((α:ℝ)-1)) * padVal (σ (pair w v i)) ∧ v' ≤ 0 := by
  have hp : 0 < ‖σ (pair w v i)‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff σ σ.injective).mpr (pair_nz h h' i))
  obtain ⟨u,o⟩ := QuarticGlobal.scaled α ha (pair_nz h h' i) (e i) σ
  have c : padVal (σ (a i)) = α * padVal (σ (pair w v i)) := by
    rw [padVal,padVal,u,log_rpow hp]
    ring
  have d : padVal (σ (a i / pair w v i)) = ((α:ℝ)-1) * padVal (σ (pair w v i)) := by
    rw [padVal,padVal,o,log_rpow hp]
    ring
  obtain ⟨Y,sy,ry⟩ := pair_root h h' hx σ i
  have nz := integral p ry sy
  have low : ((α:ℝ)-1) * padVal (σ (pair w v i)) ≤ α * padVal (σ (pair w v i)) := by
    linarith only [nz]
  dsimp only
  rw [Shape.padMin,c,d,min_eq_right low,show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  refine ⟨by ring, ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) nz)

end
end OcticGlobal
#print axioms OcticGlobal.envelope
#print axioms OcticGlobal.pair_sum
#print axioms OcticGlobal.pad

