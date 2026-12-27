import GainSlot
import GainMass
import GainLevels

/-! The discriminant term of the packet comparison is unchanged by a
levelwise change of basis. The argument permits any additional scalar
profiles, including ones supported outside the symmetric interval. -/
namespace Global366.GainLink.Packet
open NumberField Finset RealLocal MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {G I P S L : Type} [Fintype G] [Fintype I] [Fintype P] [Fintype S] [Fintype L]
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y : K} {T : Family K} {n : ℕ}

variable {q : P → Profile G} {f : S → Profile G}

def finalOrders (f : S → Profile G) (n : ℕ) (g : G) (u : ℝ) : Fin (n+1) ⊕ S → ℕ :=
  Sum.elim (fun i => Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat i.val)
    (fun k => f k g u)

omit [Fintype G] [NumberField K] [IsGalois ℚ K] in
theorem balanced_of_basis {V : Type} [AddCommGroup V] [Module K V]
    (a : P → V) (d : G → ℝ → Fin (n+1) ⊕ S → V)
    (h : ∀ g, ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)), ∀ b : ℕ, 0 < b →
      let l := fun j : {j // b ≤ q j g u} => a j.val
      let r := fun i : {i // b ≤ finalOrders f n g u i} => d g u i.val
      LinearIndependent K l ∧ LinearIndependent K r ∧
        Submodule.span K (Set.range l) = Submodule.span K (Set.range r)) :
    Balanced q f n := by
  intro g
  filter_upwards [h g] with u hu
  intro b hb
  obtain ⟨ha,hd,hs⟩ := hu b hb
  have H := level_count_of_span (fun j => q j g u) (finalOrders f n g u) b (fun j => a j.val)
    (fun i => d g u i.val) ha hd hs
  rw [Fintype.sum_sum_type] at H
  exact H

omit [Fintype G] in
theorem square_slot (hb : Balanced q f n) (g : G) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0:ℝ)),
      bundleSquares q g u - bundleSquares f g u = weightedSquares n u := by
  filter_upwards [hb g] with u hu
  have H := levels_square (fun j => q j g u) (finalOrders f n g u) (by
    intro b h
    rw [Fintype.sum_sum_type]
    exact hu b h)
  rw [Fintype.sum_sum_type] at H
  unfold bundleSquares weightedSquares
  rw [H,add_div]
  simp only [finalOrders,Sum.elim_inl,Sum.elim_inr,add_sub_cancel_right]

theorem full_squares (he : Even n) :
    (∫ u in Set.Ioi (0:ℝ), weightedSquares n u) = squareIntegral n := by
  rw [← squares_integral he]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro u hu
    exact zero_lt_one.trans_le hu.1
  intro u hu
  have ht : Trace.cut 192 u = 0 := by
    by_contra hn
    exact hu.2 (Trace.cut_support hn)
  have ha := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192) (show 0 < u from hu.1)
  have hz : orderAt (1/u) = 0 := by omega
  unfold weightedSquares
  rw [hz,ht]
  simp [Orders.order,Orders.offset]

theorem square_balance (he : Even n) (hb : Balanced q f n)
    (hq : ∀ j, FiniteMass (q j)) (hf : ∀ k, FiniteMass (f k)) :
    (∑ j, R2 (q j)) = (Fintype.card G:ℝ) * squareIntegral n + ∑ k, R2 (f k) := by
  rw [← sub_eq_iff_eq_add,mass_sum hq,mass_sum hf,← sum_sub_distrib]
  have H (g : G) : (∫ u in Set.Ioi (0:ℝ), bundleSquares q g u) -
      (∫ u in Set.Ioi (0:ℝ), bundleSquares f g u) = squareIntegral n := by
    rw [← integral_sub (mass_integrable hq g) (mass_integrable hf g),← full_squares he]
    exact integral_congr_ae (square_slot hb g)
  simp only [H,sum_const,card_univ,nsmul_eq_mul]

end
end Global366.GainLink.Packet
#print axioms Global366.GainLink.Packet.balanced_of_basis
#print axioms Global366.GainLink.Packet.square_slot
#print axioms Global366.GainLink.Packet.full_squares
#print axioms Global366.GainLink.Packet.square_balance
