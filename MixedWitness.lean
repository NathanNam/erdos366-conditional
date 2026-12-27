import ColumnWitness
import ColumnCell

/-! Choose the less expensive coordinate independently at each slot.
The earlier-slot kernel factors do not depend on the chosen axis. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {U : F.A} {x c a : ℝ}


def roof (c x : ℝ) := 2*G c x

theorem roof_continuous (c : ℝ) : Continuous (roof c) := by unfold roof G; fun_prop
theorem g_continuous (c : ℝ) : Continuous (G c) := by unfold G; fun_prop

theorem mixedPair (j : ℕ) {d z : ℝ} {B : F.A} {H : Col F → Prop}
    (hu : VExact p.val (F.atShift j U) (z/2)) (hc : VExact p.val s c)
    (hb : VExact p.val (F.atShift j B) d) (hk : ∀ X, H (B • X)) :
    JSingle F s U j H (d+G c z) ∧ JDouble F s U j H (2*d+roof c z) := by
  unfold roof G
  rcases le_total (z/2) (c-z/2) with h|h
  · rw [min_eq_left h]
    convert trialPair F j hu (c:=0) (a:=1) (.inl ⟨rfl,rfl⟩) hb hk using 2 <;> ring
  · rw [min_eq_right h]
    convert trialPair F j hu (a:=-1) (.inr ⟨hc,rfl⟩) hb hk using 2 <;> ring

theorem mixedWitness (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hc : VExact p.val s c) :
    J1 F s U (G c x) ∧ J2 F s U (roof c x) ∧
    J21 F s U (roof c x+G c (p.val*x)/p.val+2/p.val) ∧
    J22 F s U (roof c x+roof c (p.val*x)/p.val+4/p.val) ∧
    J12 F s U (G c x+roof c (p.val*x)/p.val+2/p.val) ∧
    J121 F s U (G c x+roof c (p.val*x)/p.val+G c ((p.val:ℝ)^2*x)/(p.val:ℝ)^2+
      2/p.val+3/(p.val:ℝ)^2) := by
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
  obtain ⟨b,b'⟩ := mixedPair F 0 (H:=fun _ => True) hu hc
    (show VExact p.val (F.atShift 0 1) 0 by rw [map_one]; exact VExact.one) (fun _ => trivial)
  have hsq : VExact p.val (F.atShift 1 (F.ξ 0 ^ 2)) 2 := by
    simpa using h01.pow 2
  have hu1 := shifted_depth F ht hu 1
  rw [pow_one] at hu1
  obtain ⟨d,d'⟩ := mixedPair F 1 (H:=K2 F s U 0) hu1 hc hsq (shiftTwice F 0)
  have e := (mixedPair F 1 (H:=K1 F s U 0) hu1 hc h01
    (fun X => (shiftOnce F (s:=s) (U:=U) 0 X).1)).2
  have hv : VExact p.val (F.atShift 2 (F.ξ 0 * F.ξ 1 ^ 2)) 3 := by
    rw [map_mul,map_pow]
    convert h02.mul (h12.pow 2) using 1
    norm_num
  have k := (mixedPair F 2 (H:=fun X => K1 F s U 0 X ∧ K2 F s U 1 X)
    (shifted_depth F ht hu 2) hc hv (fun X => by
      constructor
      · rw [mul_smul]
        exact (shiftOnce F (s:=s) (U:=U) 0 _).1
      · rw [mul_comm,mul_smul]
        exact shiftTwice F 1 _)).1
  have hb : J1 F s U (G c x) := by simpa only [J1,zero_add] using b
  have hb' : J2 F s U (roof c x) := by simpa only [J2,mul_zero,zero_add] using b'
  refine ⟨hb,hb',⟨_,_,hb',d,?_⟩,⟨_,_,hb',d',?_⟩,⟨_,_,hb,e,?_⟩,⟨_,_,_,hb,e,k,?_⟩⟩
  all_goals (field_simp; ring)

end
end Global366
#print axioms Global366.mixedWitness
