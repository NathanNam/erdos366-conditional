import Bonus

/-! Attainment for the first two isolated layers, s ≠ 0.
The two columns need not coincide. No compactness argument is required. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}


theorem pure {R : F.A} {Y : F.A × F.A} (hs : ‖s‖ ≤ 1)
    (he : R*Y.1 + F.br j s * Y.2 = 0) :
    first F j R s Y = 0 ∧ second F j R s Y = F.D s * F.atShift j Y.2 := by
  have hk := congrArg (F.atShift j) he
  rw [map_add,map_mul,map_mul,F.br_spec _ hs,map_zero,← first_eq] at hk
  obtain ⟨Z,hZ,hz⟩ := second_eq F j hs hk
  have hz0 := (mul_eq_zero.mp (hZ.symm.trans he)).resolve_left (F.ξ_ne j)
  rw [hz0, map_zero, zero_add] at hz
  exact ⟨hk,hz⟩

theorem repeated (R : F.A) (s : ℂ_[p]) (X : F.A × F.A) :
    ∃ Y, first F j R s Y = 0 ∧ second F j R s Y = first F j R s X := by
  let Y : F.A × F.A := (F.ξ j*X.1, F.ξ j*X.2)
  have eq : value F j R s Y = F.dual F.param * value F j R s X := by
    simp only [value, Y, map_mul, F.frob_ξ]
    ring
  refine ⟨Y,?_⟩
  simp [first,second,eq]

/-- An optimal first column and a complementary column in the kernel.
Their product isolates D exactly, even when D is zero. -/
theorem columns {R : F.A} (ht : R ∈ F.T) (hr : VExact p.val (F.atShift j R) x)
    (hc : 0 ≤ c) (hs : VExact p.val s c) :
    ∃ X Y, VExact p.val (first F j R s X) (min x c) ∧ first F j R s Y = 0 ∧
      first F j R s X * second F j R s Y = F.atShift j R * F.D s := by
  have hu := small hs.bound hc
  rcases le_total x c with h|h
  · have hn : ‖F.atShift j (F.br j s)‖ ≤ ‖F.atShift j R‖ := by
      rw [F.br_spec j hu, hr]
      exact hs.bound.mono h
    obtain ⟨T,hT⟩ := divides F j ht (F.br_mem j s) hn
    have he := pure F j (R:=R) (Y:=(-T,1)) hu (by simp [hT])
    refine ⟨(1,0),(-T,1),?_,he.1,?_⟩
    · simpa [first_eq, min_eq_left h]
    · simp [he.2, first_eq F j R s (1,0)]
  · have hn : ‖F.atShift j R‖ ≤ ‖F.atShift j (F.br j s)‖ := by
      rw [F.br_spec j hu, hs]
      exact hr.bound.mono h
    obtain ⟨T,hT⟩ := divides F j (F.br_mem j s) ht hn
    have he := pure F j (R:=R) (Y:=(-1,T)) hu (by simp [← hT])
    refine ⟨(0,1),(-1,T),?_,he.1,?_⟩
    · simpa [first_eq, min_eq_right h]
    · have ev : F.atShift j R = s * F.atShift j T := by rw [hT, map_mul, F.br_spec _ hu]
      rw [he.2, first_eq]
      simp only [map_zero, map_one, mul_zero, mul_one, zero_add, ev]
      ring

theorem attained {R : F.A} (ht : R ∈ F.T) (hr : VExact p.val (F.atShift j R) x)
    (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hd : d = c ∨ VExact p.val (F.D s) d) :
    ∃ X Y, VExact p.val (first F j R s X) (min x c) ∧ first F j R s Y = 0 ∧
      VExact p.val (first F j R s X * second F j R s Y) (min (2*min x c) (x+d)) := by
  obtain ⟨X,Y,hx,hk,he⟩ := columns F j ht hr hc hs
  rcases le_or_gt (2*min x c) (x+d) with h|h
  · obtain ⟨Z,hZ,hz⟩ := repeated F j R s X
    refine ⟨X,Z,hx,hZ,?_⟩
    rw [hz, min_eq_left h, two_mul]
    exact hx.mul hx
  · have hd' := hd.resolve_left (by
      intro e
      linarith [min_le_left x c, min_le_right x c])
    refine ⟨X,Y,hx,hk,?_⟩
    rw [he,min_eq_right h.le]
    exact hr.mul hd'

def Outputs (U : F.A) (s : ℂ_[p]) (a b : ℝ) : Prop :=
  ∃ X Y u v, Represents F j U s X u ∧ Represents F j U s Y v ∧ fst v = 0 ∧
    VExact p.val (fst u) a ∧ VExact p.val (fst u * (-snd v)) b

open Spectral93

/-- Simultaneous attainment and minimality after restoring the common shift.
Use d=c when v(Ds)≥c. Otherwise use the exact depth of Ds. -/
theorem sharp {U : F.A} (ht : U ∈ F.T) (hu : VExact p.val (F.atShift j U) (x/2))
    (hc : 0 ≤ c) (hs : VExact p.val s c)
    (hd : VBound p.val (F.D s) d) (he : d = c ∨ VExact p.val (F.D s) d) :
    Outputs F j U s (min (x/2) (c-x/2)) (min x (min d (2*c-x))) ∧
    ∀ a b, Outputs F j U s a b →
      min (x/2) (c-x/2) ≤ a ∧ min x (min d (2*c-x)) ≤ b := by
  have hR : VExact p.val (F.atShift j (U^2)) x := by
    rw [map_pow,sq]
    simpa only [add_halves] using hu.mul hu
  constructor
  · obtain ⟨X,Y,hx,hk,hxy⟩ := attained F j (F.T.pow_mem ht 2) hR hc hs he
    obtain ⟨u,hu'⟩ := exists_rep F j hu.ne s X
    obtain ⟨v,hv'⟩ := exists_rep F j hu.ne s Y
    have hv : fst v = 0 := by
      unfold first at hk
      have hv'' : F.dual (F.frob j U) * v = value F j (U^2) s Y := hv'
      rw [← hv'',fst_mul,F.fst_dual,← Fontaine.atShift_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hu.ne
    obtain ⟨ha,_,hb⟩ := restored F j hu' hv' hv
    refine ⟨X,Y,u,v,hu',hv',hv,?_,?_⟩
    · rw [ha] at hx
      have ht' := hx.div hu
      rw [mul_div_cancel_left₀ _ hu.ne, ← min_sub_sub_right, show x-x/2=x/2 by ring] at ht'
      exact ht'
    · rw [ha,hb,mul_mul_mul_comm] at hxy
      have ht' := hxy.div (hu.mul hu)
      rw [mul_div_cancel_left₀ _ (hu.mul hu).ne,add_halves] at ht'
      convert ht' using 1
      rw [← min_sub_sub_right,add_sub_cancel_left,min_left_comm x d]
      rcases le_total x c with h|h
      · rw [min_eq_left h,min_eq_left (by linarith : x ≤ 2*c-x),show 2*x-x=x by ring,min_comm]
      · rw [min_eq_right h,min_eq_right (by linarith : 2*c-x ≤ x),min_comm]
  · rintro a b ⟨X,Y,u,v,hu',hv',hv,ha,hb⟩
    have hU : VExact p.val (F.atShift j U) (x/1/2) := by simpa
    constructor
    · apply ha.bound_iff.mp
      simpa [layerOne] using one F j hU hs.bound hu'
    · apply hb.bound_iff.mp
      simpa [layerTwo] using two F j ht hU hc hs.bound hd hu' hv' hv

end
end Read366
#print axioms Read366.pure
#print axioms Read366.repeated
#print axioms Read366.columns
#print axioms Read366.attained
#print axioms Read366.sharp
