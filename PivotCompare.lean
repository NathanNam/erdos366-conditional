import PivotUnfold

/-! Degree-one readings with at most two layers only see the
normalized coefficient rows modulo the square of the slot parameter.
This controls the total in every even degree via direct_schedule. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets PivotMean Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {p : Nat.Primes} {A ι : Type} [CommRing A]
variable {P : Point p A} {v w x y : A} {j : ℕ}

theorem quotient_compare (hw : P.θ w ≠ 0) (hv : P.θ v ≠ 0)
    (hd : P.ξ^2 ∣ x*w-y*v) (hj : j < 2) {z : A} (hx : x = P.ξ^j*z) :
    ∃ t, y = P.ξ^j*t ∧ P.θ z / P.θ v = P.θ t / P.θ w := by
  have he : P.ξ^(j+1) ∣ x*w-y*v := (pow_dvd_pow _ hj).trans hd
  have hb : P.ξ^j ∣ y*v := by
    have h1 : P.ξ^j ∣ x*w := dvd_mul_of_dvd_left ⟨z,hx⟩ _
    have h2 := (pow_dvd_pow P.ξ (Nat.le_succ j)).trans he
    simpa only [sub_sub_cancel] using dvd_sub h1 h2
  rw [mul_comm,(P.cancel hv _ _)] at hb
  obtain ⟨t,ht⟩ := hb
  refine ⟨t,ht,?_⟩
  rw [hx,ht,mul_assoc,mul_assoc _ t,← mul_sub,pow_succ,(P.reg.pow _).dvd_cancel_left] at he
  have hh := (P.ker _).mpr he
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at hh
  exact (div_eq_div_iff hv hw).mpr hh

variable (R : ι → Point p A) (V W : ι → A) (S T : ι → Quad A)
def Agree : Prop :=
  ∀ i u, (R i).ξ^2 ∣ applyRow 1 (mat 1 (S i)) 1 u * W i -
    applyRow 1 (mat 1 (T i)) 1 u * V i

variable {R V W S T}
theorem Agree.symm (h : Agree R V W S T) : Agree R W V T S := by
  intro i u
  rw [← neg_sub]
  exact dvd_neg.mpr (h i u)

theorem simple_one (k : ι → ℕ) (u : ℕ → A) :
    prefixKernel R 1 S k u ↔ ∀ i, (R i).ξ^(k i) ∣ applyRow 1 (mat 1 (S i)) 1 u := by
  constructor
  · intro h i
    simpa using h i 1 le_rfl
  · intro h i r hr
    interval_cases r
    · simp
    · simpa using h i

theorem Agree.prefix_imp (hv : ∀ i, (R i).θ (V i) ≠ 0) (h : Agree R V W S T)
    {k : ι → ℕ} (hk : ∀ i, k i ≤ 2) {u : ℕ → A} (hu : prefixKernel R 1 S k u) :
    prefixKernel R 1 T k u := by
  rw [simple_one] at hu ⊢
  intro i
  have h1 := dvd_mul_of_dvd_left (hu i) (W i)
  have h2 := (pow_dvd_pow _ (hk i)).trans (h i u)
  have hm := dvd_sub h1 h2
  rw [sub_sub_cancel,mul_comm _ (V i),(R i).cancel (hv i)] at hm
  exact hm

theorem one_mem {k : ι → ℕ} {i : ι} {b : ℝ} :
    b ∈ originalValues R V 1 S k i 0 1 ↔ ∃ u, prefixKernel R 1 S k u ∧ ∃ z,
      applyRow 1 (mat 1 (S i)) 1 u = (R i).ξ^(k i)*z ∧ (R i).θ z ≠ 0 ∧
      ord p ((R i).θ z / (R i).θ (V i)) = b := by
  simp only [originalValues,Set.mem_ofPred_eq,one_mul,add_zero,pow_one]
  constructor
  · rintro ⟨u,hu,_,hz⟩
    exact ⟨u,hu,hz⟩
  · rintro ⟨u,hu,hz⟩
    refine ⟨u,hu,⟨fun l hl => ?_,fun l h1 h2 => by omega⟩,hz⟩
    simpa using hu i l hl

theorem Agree.subset (hv : ∀ i, (R i).θ (V i) ≠ 0) (hw : ∀ i, (R i).θ (W i) ≠ 0)
    (h : Agree R V W S T) {k : ι → ℕ} (hk : ∀ i, k i ≤ 2) {i : ι} (hi : k i < 2) :
    originalValues R V 1 S k i 0 1 ⊆ originalValues R W 1 T k i 0 1 := by
  intro b hb
  obtain ⟨u,hu,z,hz,hn,hb⟩ := one_mem.mp hb
  obtain ⟨t,ht,he⟩ := quotient_compare (hw i) (hv i) (h i u) hi hz
  refine one_mem.mpr ⟨u,h.prefix_imp hv hk hu,t,ht,?_,by rw [← he,hb]⟩
  intro h0
  rw [h0,zero_div] at he
  exact div_ne_zero hn (hv i) he

variable [DecidableEq ι] (D : Data ι)
theorem Agree.blocks (hv : ∀ i, (R i).θ (V i) ≠ 0) (hw : ∀ i, (R i).θ (W i) ≠ 0)
    (h : Agree R V W S T) (k : ι → ℕ) (L : List ι) (hk : ∀ i, k i + L.count i ≤ 2) :
    originalBlocks R D V 1 S k L = originalBlocks R D W 1 T k L := by
  induction L generalizing k with
  | nil => rfl
  | cons i L ih =>
    have hk' (j : ι) : k j ≤ 2 := (Nat.le_add_right _ _).trans (hk j)
    have hi : k i < 2 := by have := hk i; simp at this; omega
    have he := Set.Subset.antisymm (h.subset hv hw hk' hi) (h.symm.subset hw hv hk' hi)
    have hh (j : ι) : Chart.bump k i j + L.count j ≤ 2 := by
      have := hk j
      by_cases hj : j = i <;> simp [Chart.bump,hj,Ne.symm] at this ⊢
      all_goals omega
    rw [originalBlocks,originalBlocks,ih _ hh]
    simp [sum_range_succ,he]

end
end Global366.SymStep
#print axioms Global366.SymStep.quotient_compare
#print axioms Global366.SymStep.Agree.blocks
