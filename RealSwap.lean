import ChangeCombined

/-! Exchange of two successive integral readings. The excess cost imposed
by the other reading can be tested by whether a scalar times every initial
column is a sum of columns in the two vanishing submodules. This condition
is symmetric, even for readings at different Frobenius shifts. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {F : Fontaine p} {m : ℕ} {ι : Type} [DecidableEq ι]
variable (B : Rows F ι m)

def captures (k : ι → ℕ) (i j : ι) (Z : F.A) : Prop :=
  ∀ u ∈ B.ker k, ∃ v ∈ B.ker (Rows.inc k j),
    B.read i (k i) v = F.atShift (B.slot i) Z * B.read i (k i) u

theorem captures_symm (k : ι → ℕ) (i j : ι) (Z : F.A)
    (h : captures B k i j Z) : captures B k j i Z := by
  intro u hu
  obtain ⟨v,hv,he⟩ := h u hu
  obtain ⟨hv',hj⟩ := (B.next k j v).mp hv
  let w := Z • u - v
  have hw : w ∈ B.ker k := (B.ker k).sub_mem ((B.ker k).smul_mem _ hu) hv'
  have hwv (l : ι) : B.read l (k l) w + B.read l (k l) v =
      F.atShift (B.slot l) Z * B.read l (k l) u := by
    rw [← (B.linear k l).1 w hw v hv', show w + v = Z • u from sub_add_cancel ..,
      (B.linear k l).2 Z u hu]
  refine ⟨w,(B.next k i w).mpr ⟨hw,?_⟩,?_⟩
  · exact add_right_cancel ((hwv i).trans (by rw [zero_add,he]))
  · simpa only [hj,add_zero] using hwv j

def excess (k : ι → ℕ) (i j : ι) : ℝ :=
  B.discount i * (sInf (B.values (Rows.inc k j) i) - sInf (B.values k i))

variable [Fintype ι] (hb : B.Independent) (k : ι → ℕ) (hk : (B.ker k).FG)

include hb hk

omit [DecidableEq ι] in
/-- The image is exactly the closed ball described by its attained minimum. -/
theorem read_ball (i : ι) :
    ∃ z : ℂ_[p], VExact p.val z (sInf (B.values k i)) ∧
      (∀ u ∈ B.ker k, ‖B.read i (k i) u‖ ≤ ‖z‖) ∧
      (∀ y : ℂ_[p], ‖y‖ ≤ ‖z‖ → ∃ u ∈ B.ker k, B.read i (k i) u = y) := by
  obtain ⟨z,hz,hm,hmax,hall⟩ := B.image hb hk i
  rw [hm.csInf_eq]
  refine ⟨z,VExact.of_log hz,?_,?_⟩
  · intro u hu
    obtain ⟨t,ht,h⟩ := hmax u hu
    rw [h,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  · intro y hy
    have h : ‖y / z‖ ≤ 1 := by
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hz)).mpr hy
    simpa only [mul_div_cancel₀ _ hz] using hall _ h

theorem excess_nonneg (i j : ι) (hij : i ≠ j) : 0 ≤ excess B k i j := by
  obtain ⟨_,_,h,_,_⟩ := B.image hb hk i
  obtain ⟨_,_,h',_,_⟩ := B.image hb (B.fg_next hk j) i
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  unfold excess Rows.discount
  rw [h.csInf_eq,h'.csInf_eq]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (h.2 ?_))
  obtain ⟨u,hu,hn,he⟩ := h'.1
  rw [show Rows.inc k j i = k i by simp [Rows.inc,hij]] at hn he
  exact ⟨u,((B.next k j u).mp hu).1,hn,he⟩

theorem excess_iff (i j : ι) (hij : i ≠ j) {q : ℚ} {Z : F.A}
    (hZ : RationalShift F (2*q) Z) : excess B k i j ≤ q ↔ captures B k i j Z := by
  obtain ⟨z,hz,hmax,hall⟩ := read_ball B hb k hk i
  obtain ⟨w,hw,hmax',hall'⟩ := read_ball B hb _ (B.fg_next hk j) i
  rw [show Rows.inc k j i = k i by simp [Rows.inc,hij]] at hmax' hall'
  have hs : VExact p.val (F.atShift (B.slot i) Z) ((p.val:ℝ)^(B.slot i) * q) := by
    convert hZ.2 (B.slot i) using 1
    push_cast
    ring
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have he : excess B k i j ≤ q ↔ ‖F.atShift (B.slot i) Z * z‖ ≤ ‖w‖ := by
    rw [excess,Rows.discount,one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity),
      sub_le_iff_le_add, mul_comm (q:ℝ),hw]
    exact (hs.mul hz).bound_iff.symm
  rw [he]
  constructor
  · intro h u hu
    apply hall'
    apply le_trans _ h
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax u hu) (norm_nonneg _)
  · intro h
    obtain ⟨u,hu,heq⟩ := hall z le_rfl
    obtain ⟨v,hv,hve⟩ := h u hu
    rw [← heq,← hve]
    exact hmax' v hv

theorem excess_le (i j : ι) (hij : i ≠ j) : excess B k i j ≤ excess B k j i := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have hq0 : (0:ℝ) ≤ q := (excess_nonneg B hb k hk j i hij.symm).trans hq.le
  have hq0' : (0:ℚ) ≤ q := by exact_mod_cast hq0
  obtain ⟨Z,hZ⟩ := shift_exists F (2*q) (by positivity)
  have hc := (excess_iff B hb k hk j i hij.symm hZ).mp hq.le
  exact hq'.not_ge ((excess_iff B hb k hk i j hij hZ).mpr (captures_symm B k j i Z hc))

theorem swap (i j : ι) : B.cost k [i,j] = B.cost k [j,i] := by
  by_cases hij : i = j
  · rw [hij]
  have h := le_antisymm (excess_le B hb k hk i j hij) (excess_le B hb k hk j i (Ne.symm hij))
  simp only [Rows.cost,add_zero]
  unfold excess at h
  linarith

end
end Global366.RealLocal
#print axioms Global366.RealLocal.captures_symm
#print axioms Global366.RealLocal.read_ball
#print axioms Global366.RealLocal.excess_nonneg
#print axioms Global366.RealLocal.excess_iff
#print axioms Global366.RealLocal.excess_le
#print axioms Global366.RealLocal.swap
