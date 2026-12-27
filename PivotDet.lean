import PivotList

/-! Every ordered simultaneous list has minimum valuations, and their
sum equals the valuation of its determinant. This also gives an actual
minimum over the original arithmetic columns by lifting coordinates. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} {m : ℕ} {A : Type} [CommRing A]
local notation "K" => ℂ_[p]
local notation "Mat" => Matrix (Fin m) (Fin m) K

theorem list_exact {g : Mat} {b : ℝ} (hg : VExact p.val g.det b) :
    (∀ i, IsLeast (listValues g i) (sInf (listValues g i))) ∧ listCost g = b := by
  obtain ⟨U,V,v,huv,_,hu,hv,hd,ht,he,hs⟩ := reduce_with_sum hg
  have hn : (g*U).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hg.ne (norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero))
  have H (i : Fin m) : IsLeast (listValues g i) (v i) := by
    rw [← list_change huv hu hv]
    have e := diag_min ht hn i
    rwa [show ord p ((g*U) i i) = v i from (he i).log_eq] at e
  constructor
  · intro i
    rw [(H i).csInf_eq]
    exact H i
  · exact (sum_congr rfl (fun i _ => (H i).csInf_eq)).trans hs

def integralValues (P : Point p A) (N : Matrix (Fin m) (Fin m) A) (i : Fin m) : Set ℝ :=
  {x | ∃ u : Fin m → A, (∀ l, l < i → P.θ ((N *ᵥ u) l) = 0) ∧
    P.θ ((N *ᵥ u) i) ≠ 0 ∧ ord p (P.θ ((N *ᵥ u) i)) = x}

theorem integral_eq (P : Point p A) (N : Matrix (Fin m) (Fin m) A) (i : Fin m) :
    integralValues P N i = listValues (N.map P.θ) i := by
  have hm (u : Fin m → A) (l : Fin m) : P.θ ((N *ᵥ u) l) =
      (N.map P.θ *ᵥ (P.θ ∘ u)) l := by
    simp only [mulVec,dotProduct,map_sum,map_mul,Function.comp_apply,Matrix.map_apply]
  ext x
  constructor
  · rintro ⟨u,hu,hne,hx⟩
    simp only [hm] at hu hne hx
    exact ⟨P.θ ∘ u,fun j => P.small (u j),hu,hne,hx⟩
  · rintro ⟨v,hv,h0,hne,hx⟩
    choose u hu using (fun j => P.lift (v j) (hv j))
    have he : P.θ ∘ u = v := funext hu
    refine ⟨u,?_,?_,?_⟩ <;> simp only [hm,he] <;> assumption

theorem integral_list {P : Point p A} {N : Matrix (Fin m) (Fin m) A} {b : ℝ}
    (h : VExact p.val (P.θ N.det) b) :
    (∀ i, IsLeast (integralValues P N i) (sInf (integralValues P N i))) ∧
      (∑ i, sInf (integralValues P N i)) = b := by
  rw [RingHom.map_det] at h
  simp only [integral_eq]
  exact list_exact h

theorem full_minima {n : ℕ} {P : Point p A}
    {M N : Matrix (Fin (n+1)) (Fin (n+1)) A} {k : Fin (n+1) → ℕ}
    {ι : Type} (s : Finset ι) (u : Aˣ) (y : ι → A) (m : ι → ℕ) (z : ι → ℝ)
    (hy : ∀ i ∈ s, VExact p.val (P.θ (y i)) (z i))
    (hrow : ∀ i j, M i j = P.ξ^(k i) * N i j)
    (hd : P.ξ^((∑ i, k i)+1) ∣ M.det -
      P.ξ^(∑ i, k i) * ((u:A) * ∏ i ∈ s, y i ^ ((n+1)*m i))) :
    (∀ i, IsLeast (integralValues P N i) (sInf (integralValues P N i))) ∧
    (∑ i, sInf (integralValues P N i)) = (n+1:ℝ) * ∑ i ∈ s, z i * m i ∧
    ∀ w, (∀ i, P.ξ^(k i+1) ∣ (M *ᵥ w) i) ↔ ∃ v : Fin (n+1) → A, w = P.ξ • v := by
  obtain ⟨he,hk⟩ := full_step s u y m z hy hrow hd
  obtain ⟨ha,hb⟩ := integral_list he
  exact ⟨ha,hb,hk⟩

end
end Global366.SymStep
#print axioms Global366.SymStep.list_exact
#print axioms Global366.SymStep.integral_eq
#print axioms Global366.SymStep.integral_list
#print axioms Global366.SymStep.full_minima
