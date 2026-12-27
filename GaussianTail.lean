import ColumnWitness

/-! At two the second axis gives a pair after the first two
readings vanish. Both axes are available after the first three
readings of the 1,2,1 word vanish. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {U : F.A} {x c : ℝ}

theorem gaussianAxes (hp : p.val = 2) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2)) (_hc : 0 ≤ c) (hs : VExact p.val s c) :
    JSingle F s U 1 (K2 F s U 0) (2+c-x) ∧
    JDouble F s U 1 (K2 F s U 0) (2*(2+c-x)) ∧
    JSingle F s U 2 (fun X => K1 F s U 0 X ∧ K2 F s U 1 X) (3+2*x) ∧
    JSingle F s U 2 (fun X => K1 F s U 0 X ∧ K2 F s U 1 X) (3+c-2*x) := by
  have h₁ : VExact p.val (F.atShift 1 U) x := by
    convert shifted_depth F ht hu 1 using 1
    rw [hp,Nat.cast_ofNat]
    ring
  have h₂ : VExact p.val (F.atShift 2 U) (2*x) := by
    convert shifted_depth F ht hu 2 using 1
    rw [hp,Nat.cast_ofNat]
    ring
  have pp := pgt p
  have h01 : VExact p.val (F.atShift 1 (F.ξ 0)) 1 := by
    simpa only [min_eq_left pp.le] using contact F 0 1 (up (p:=p) 0) pp.ne'
  have h12 : VExact p.val (F.atShift 2 (F.ξ 1)) 1 := by
    simpa only [min_eq_left pp.le] using contact F 1 2 (up (p:=p) 1) pp.ne'
  have h02 : VExact p.val (F.atShift 2 (F.ξ 0)) 1 := by
    have hh : 1 < (p.val:ℝ)^2 := by nlinarith
    simpa only [min_eq_left hh.le] using contact F 0 2
      (show (p.val:ℝ)^2 = (p.val:ℝ)^2 * (p.val:ℝ)^0 by simp) hh.ne'
  have hsq : VExact p.val (F.atShift 1 (F.ξ 0 ^ 2)) 2 := by simpa using h01.pow 2
  have pair := trialPair F 1 (H:=K2 F s U 0) h₁ (Or.inr ⟨hs,rfl⟩) hsq (shiftTwice F 0)
  rw [show 2+c+ -1*x = 2+c-x by ring] at pair
  have hv : VExact p.val (F.atShift 2 (F.ξ 0 * F.ξ 1 ^ 2)) 3 := by
    rw [map_mul,map_pow]
    convert h02.mul (h12.pow 2) using 1
    norm_num
  let H := fun X => K1 F s U 0 X ∧ K2 F s U 1 X
  have hk (X : Col F) : H ((F.ξ 0 * F.ξ 1 ^ 2) • X) := by
    constructor
    · rw [mul_smul]
      exact (shiftOnce F (s:=s) (U:=U) 0 _).1
    · rw [mul_comm,mul_smul]
      exact shiftTwice F 1 _
  refine ⟨pair.1,pair.2,?_,?_⟩
  · simpa using (trialPair F 2 (H:=H) (s:=s) h₂ (Or.inl ⟨rfl,rfl⟩) hv hk).1
  · simpa only [neg_one_mul,sub_eq_add_neg] using
      (trialPair F 2 (H:=H) h₂ (Or.inr ⟨hs,rfl⟩) hv hk).1

end
end Global366
#print axioms Global366.gaussianAxes
