import BriefContact
import BriefMeasure

/-! Recover the contact terms directly from the positive-frequency integral. -/
namespace Global366.Fixed
open MeasureTheory PrimeTrace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def integrand (q : ℕ) (u : ℝ) := (Trace.cut 192 u:ℝ) * Trace.cut 192 (u/q) / u^2
def dilate (q : ℕ) := ∫ u in Set.Ioi (0:ℝ), integrand q u

theorem dilate_tail (q : ℕ) (hq : 192 ≤ q) : dilate q = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have h : (Trace.cut 192 u:ℝ) * Trace.cut 192 (u/q) = 0 := by
    exact_mod_cast cut_mul_cut_div_zero q u hq hu
  rw [integrand,h,zero_div]

theorem dilate_cell (j q : ℕ) (hj : 1 ≤ j) (hu : j < 192) (hq : 1 ≤ q) :
    IntegrableOn (integrand q) (Set.Ico (j:ℝ) (j+1)) ∧
    (∫ u in Set.Ico (j:ℝ) (j+1), integrand q u) =
      (d j:ℝ)*d (j/q) / ((j:ℝ)*(j+1)) := by
  have he : Set.EqOn (integrand q) (fun u => (d j:ℝ)*d (j/q)/u^2) (Set.Ico (j:ℝ) (j+1)) := by
    intro u h
    rw [integrand,cut_cell j u hj hu h.1 h.2,cut_div_cell q j u hq hj hu h.1 h.2]
    push_cast
    rfl
  rw [integrableOn_congr_fun he measurableSet_Ico,setIntegral_congr_fun measurableSet_Ico he]
  exact length_cell _ j hj

theorem dilate_formula (q : ℕ) (hq : 1 ≤ q) (v : ℝ) :
    v * dilate q = ∑ j ∈ (cells q).toFinset, cell v q j := by
  have he : dilate q = ∫ u in Set.Ico (1:ℝ) 192, integrand q u := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro u hu
      exact zero_lt_one.trans_le hu.1
    intro u hu
    have hz : Trace.cut 192 u = 0 := by
      by_contra h
      exact hu.2 (Trace.cut_support h)
    simp [integrand,hz]
  let I := (Finset.range 191).image (fun m => m+1)
  have hI (j : ℕ) : j ∈ I ↔ 1 ≤ j ∧ j < 192 := by
    simp only [I,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨m,hm,rfl⟩
      omega
    · intro h
      exact ⟨j-1,by omega,by omega⟩
  have hs : (cells q).toFinset ⊆ I := by
    intro j hj
    rw [List.mem_toFinset,mem_cells] at hj
    exact (hI j).mpr (by omega)
  rw [he,cutoff_sum _ (fun j hj hu => (dilate_cell j q hj hu hq).1),Finset.mul_sum]
  calc
    _ = ∑ j ∈ I, cell v q j := by
      rw [Finset.sum_image (show Set.InjOn (fun m : ℕ => m+1) (↑(Finset.range 191) : Set ℕ)
        from fun i _ j _ h => Nat.add_right_cancel h)]
      apply Finset.sum_congr rfl
      intro m hm
      have := Finset.mem_range.mp hm
      rw [(dilate_cell (m+1) q (by omega) (by omega) hq).2,cell]
      ring
    _ = _ := by
      symm
      apply Finset.sum_subset hs
      intro j hj hn
      rw [List.mem_toFinset,mem_cells] at hn
      have := (hI j).mp hj
      simp [cell,d_div_zero j q (by omega)]

end
end Global366.Fixed
#print axioms Global366.Fixed.dilate_tail
#print axioms Global366.Fixed.dilate_formula
