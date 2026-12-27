import Bridge366

/-! Trial columns on either coordinate axis. At a later slot, each
earlier layer is cleared by one factor of its own parameter. At the
slot being read, multiplying by its parameter moves an output to the
second reading without changing its value. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {U : F.A} {x c a : ℝ}

private theorem shiftVal (j : ℕ) (B : F.A) (X : Col F) :
    value F j (U^2) s (B • X) =
      F.dual (F.frob j B) * value F j (U^2) s X := by
  change value F j (U^2) s (B * X.1,B * X.2) = _
  simp only [value,map_mul]
  ring

theorem shiftOnce (j : ℕ) (X : Col F) :
    K1 F s U j (F.ξ j • X) ∧
    second F j (U^2) s (F.ξ j • X) = first F j (U^2) s X := by
  simp [K1,first,second,shiftVal]

theorem shiftTwice (j : ℕ) (X : Col F) : K2 F s U j (F.ξ j^2 • X) := by
  rw [sq,mul_smul]
  have h := shiftOnce F (s:=s) (U:=U) j (F.ξ j • X)
  exact ⟨h.1,h.2.trans (shiftOnce F (s:=s) (U:=U) j X).1⟩

theorem trialPair (j : ℕ) {d u : ℝ} {B : F.A} {H : Col F → Prop}
    (hu : VExact p.val (F.atShift j U) u)
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val s c ∧ a= -1))
    (hb : VExact p.val (F.atShift j B) d) (hk : ∀ X, H (B • X)) :
    JSingle F s U j H (d+c+a*u) ∧ JDouble F s U j H (2*(d+c+a*u)) := by
  have hbase : ∃ X : Col F, VExact p.val (first F j (U^2) s X) (c+a*u+u) := by
    rcases hc with ⟨rfl,rfl⟩|⟨hs,rfl⟩
    · refine ⟨(1,0),?_⟩
      simpa [first_eq,sq] using hu.mul hu
    · refine ⟨(0,1),?_⟩
      simpa [first_eq] using hs
  obtain ⟨X,hX⟩ := hbase
  let Y := B • X
  have hv : VExact p.val (first F j (U^2) s Y) (d+(c+a*u+u)) := by
    rw [first,show Y = B • X from rfl,shiftVal,fst_mul,F.fst_dual]
    exact hb.mul hX
  have hY : H Y := hk X
  have hY' : H (F.ξ j • Y) := by rw [show Y = B • X from rfl,smul_comm]; exact hk _
  obtain ⟨z,hz⟩ := exists_rep F j hu.ne s Y
  obtain ⟨y,hy⟩ := exists_rep F j hu.ne s (F.ξ j • Y)
  obtain ⟨h1,h2⟩ := shiftOnce F (s:=s) (U:=U) j Y
  have h0 := (K1_iff F hu.ne hy).mp h1
  obtain ⟨e1,_,e2⟩ := restored F j hz hy h0
  have vz : VExact p.val (fst z) (d+c+a*u) := by
    rw [e1] at hv
    have v := hv.div hu
    rw [mul_div_cancel_left₀ _ hu.ne] at v
    convert v using 1
    ring
  have ey : -snd y = fst z := mul_left_cancel₀ hu.ne (e2.symm.trans (h2.trans e1))
  refine ⟨⟨Y,z,hY,hz,vz⟩,⟨Y,F.ξ j • Y,z,y,hY,hY',hz,hy,h0,?_⟩⟩
  rw [ey,two_mul]
  exact vz.mul vz

theorem columnWitness (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hc : (c=0 ∧ a=1) ∨ (VExact p.val s c ∧ a= -1)) :
    J1 F s U (c+a*x/2) ∧ J2 F s U (2*c+a*x) ∧
    J21 F s U (2*c+c/p.val+3*a*x/2+2/p.val) ∧
    J22 F s U (2*c+2*c/p.val+2*a*x+4/p.val) ∧
    J12 F s U (c+2*c/p.val+3*a*x/2+2/p.val) ∧
    J121 F s U (c+2*c/p.val+c/(p.val:ℝ)^2+2*a*x+2/p.val+3/(p.val:ℝ)^2) := by
  have hp := pgt p
  have hpn : (p.val:ℝ) ≠ 0 := by linarith
  have h01 : VExact p.val (F.atShift 1 (F.ξ 0)) 1 := by
    simpa only [min_eq_left hp.le] using contact F 0 1 (up (p:=p) 0) hp.ne'
  have h12 : VExact p.val (F.atShift 2 (F.ξ 1)) 1 := by
    simpa only [min_eq_left hp.le] using contact F 1 2 (up (p:=p) 1) hp.ne'
  have h02 : VExact p.val (F.atShift 2 (F.ξ 0)) 1 := by
    have hh : 1 < (p.val:ℝ)^2 := by nlinarith
    simpa only [min_eq_left hh.le] using contact F 0 2
      (show (p.val:ℝ)^2 = (p.val:ℝ)^2 * (p.val:ℝ)^0 by simp) hh.ne'
  obtain ⟨b,b'⟩ := trialPair F 0 (H:=fun _ => True) hu hc
    (show VExact p.val (F.atShift 0 1) 0 by rw [map_one]; exact VExact.one) (fun _ => trivial)
  have hsq : VExact p.val (F.atShift 1 (F.ξ 0 ^ 2)) 2 := by
    simpa using h01.pow 2
  have hu1 := shifted_depth F ht hu 1
  rw [pow_one] at hu1
  obtain ⟨d,d'⟩ := trialPair F 1 (H:=K2 F s U 0) hu1 hc hsq (shiftTwice F 0)
  have e := (trialPair F 1 (H:=K1 F s U 0) hu1 hc h01
    (fun X => (shiftOnce F (s:=s) (U:=U) 0 X).1)).2
  have hv : VExact p.val (F.atShift 2 (F.ξ 0 * F.ξ 1 ^ 2)) 3 := by
    rw [map_mul,map_pow]
    convert h02.mul (h12.pow 2) using 1
    norm_num
  have k := (trialPair F 2 (H:=fun X => K1 F s U 0 X ∧ K2 F s U 1 X)
    (shifted_depth F ht hu 2) hc hv (fun X => by
      constructor
      · rw [mul_smul]
        exact (shiftOnce F (s:=s) (U:=U) 0 _).1
      · rw [mul_comm,mul_smul]
        exact shiftTwice F 1 _)).1
  have hb : J1 F s U (c+a*x/2) := by unfold J1; convert b using 1; ring
  have hb' : J2 F s U (2*c+a*x) := by unfold J2; convert b' using 1; ring
  refine ⟨hb,hb',⟨_,_,hb',d,?_⟩,⟨_,_,hb',d',?_⟩,⟨_,_,hb,e,?_⟩,⟨_,_,_,hb,e,k,?_⟩⟩
  all_goals (field_simp; ring)

end
end Global366
#print axioms Global366.columnWitness
