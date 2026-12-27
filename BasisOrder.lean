import Bridge366
import ZeroBasis

/-! At weight zero both orders are independent of the primitive flag
chosen to give an integral chart of the same projective point. We compare
the direct cell minima at unit shift, then the full reverse reading sets. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {p : Nat.Primes} {F : Fontaine p} {s t : ℂ_[p]} {M : Col F → Col F}
  {q : ℂ_[p]} {z : ℝ}

private theorem oneSingle (j : ℕ) (H : Col F → Prop) :
    JSingle F s 1 j H z ↔ Single F j s H z := by
  simp [JSingle, Represents, Single, first]

private theorem oneDouble (j : ℕ) (H : Col F → Prop) :
    JDouble F s 1 j H z ↔ Double F j s H z := by
  simp [JDouble, Represents, Double, first, second]

private theorem oneK₁ (j : ℕ) : K1 F s 1 j = (fun X => first F j 1 s X = 0) := by
  funext X
  simp [K1]

private theorem oneK₂ (j : ℕ) : K2 F s 1 j = K F j s := by
  funext X
  simp [K2,K1,K]

private theorem cellTransport (F : Fontaine p) {x y : ℂ_[p]} {u v : Test p}
    (hu : Fits u x y) (hv : Fits v x y)
    (W : ℂ_[p] → F.A → ℝ → Prop)
    (hw : ∀ s, W s ∈ [J1 F s,J2 F s,J21 F s,J22 F s,J12 F s,J121 F s])
    (eq : ∀ z, W u.s 1 z ↔ W v.s 1 z)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    cell F (W u.s) 0 a b = cell F (W v.s) 0 a b := by
  obtain ⟨A,hA⟩ := hu.1
  obtain ⟨B,hB⟩ := hv.1
  have hU := minimum_curve F u.s hA.2.1 (hw _) le_rfl ha hab
  have hV := minimum_curve F v.s hB.2.1 (hw _) le_rfl ha hab
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hab.le]
  intro r hr
  have h1 : VExact p.val (F.atShift 0 1) (0/r/2) := by
    rw [map_one,zero_div,zero_div]
    exact VExact.one
  have m1 := hU.2 r hr 1 F.T.one_mem h1
  have m2 := hV.2 r hr 1 F.T.one_mem h1
  have e : {z | W u.s 1 z} = {z | W v.s 1 z} := Set.ext eq
  rw [e] at m1
  exact m1.unique m2

namespace BasisMap
variable (hm : BasisMap F s t M q)
include hm

private theorem move1 (hz : J1 F s 1 z) : J1 F t 1 z := by
  simp only [J1,oneSingle] at hz ⊢
  exact hm.single 0 (fun _ _ => trivial) hz

private theorem move2 (hz : J2 F s 1 z) : J2 F t 1 z := by
  simp only [J2,oneDouble] at hz ⊢
  exact hm.double 0 (fun _ _ => trivial) hz

private theorem move21 (hz : J21 F s 1 z) : J21 F t 1 z := by
  simp only [J21,oneSingle,oneK₂] at hz ⊢
  obtain ⟨a,b,ha,hb,e⟩ := hz
  exact ⟨a,b,hm.move2 ha,hm.single 1 (fun _ => hm.kernel 0) hb,e⟩

private theorem move22 (hz : J22 F s 1 z) : J22 F t 1 z := by
  simp only [J22,oneDouble,oneK₂] at hz ⊢
  obtain ⟨a,b,ha,hb,e⟩ := hz
  exact ⟨a,b,hm.move2 ha,hm.double 1 (fun _ => hm.kernel 0) hb,e⟩

private theorem move12 (hz : J12 F s 1 z) : J12 F t 1 z := by
  simp only [J12,oneDouble,oneK₁] at hz ⊢
  obtain ⟨a,b,ha,hb,e⟩ := hz
  exact ⟨a,b,hm.move1 ha,hm.double 1 (fun _ => hm.vanish 0) hb,e⟩

private theorem move121 (hz : J121 F s 1 z) : J121 F t 1 z := by
  simp only [J121,oneDouble,oneSingle,oneK₁,oneK₂] at hz ⊢
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := hz
  exact ⟨a,b,c,hm.move1 ha,hm.double 1 (fun _ => hm.vanish 0) hb,
    hm.single 2 (fun _ h => ⟨hm.vanish 0 h.1,hm.kernel 1 h.2⟩) hc,e⟩

private theorem moveA2 (hz : A2 F s z) : A2 F t z :=
  hm.double 0 (fun _ _ => trivial) hz

private theorem moveA21 (hz : A21 F s z) : A21 F t z := by
  obtain ⟨a,b,ha,hb,e⟩ := hz
  exact ⟨a,b,hm.moveA2 ha,hm.single 1 (fun _ => hm.kernel 0) hb,e⟩

private theorem moveA22 (hz : A22 F s z) : A22 F t z := by
  obtain ⟨a,b,ha,hb,e⟩ := hz
  exact ⟨a,b,hm.moveA2 ha,hm.double 1 (fun _ => hm.kernel 0) hb,e⟩

private theorem moveA12 (hz : A12 F s z) : A12 F t z := by
  obtain ⟨a,b,ha,hb,e⟩ := hz
  exact ⟨a,b,hm.double 1 (fun _ _ => trivial) ha,hm.single 0 (fun _ => hm.kernel 1) hb,e⟩

private theorem moveA121 (hz : A121 F s z) : A121 F t z := by
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := hz
  exact ⟨a,b,c,hm.double 1 (fun _ _ => trivial) ha,hm.single 0 (fun _ => hm.kernel 1) hb,
    hm.single 2 (fun _ h => ⟨hm.kernel 1 h.1,hm.vanish 0 h.2⟩) hc,e⟩

theorem back_subset : backSet F s ⊆ backSet F t := by
  unfold backSet
  split
  · rintro r ⟨a,b,c,ha,hb,hc,e⟩
    exact ⟨a,b,c,hm.moveA22 ha,hm.moveA21 hb,hm.moveA121 hc,e⟩
  · rintro r ⟨a,b,c,ha,hb,hc,e⟩
    exact ⟨a,b,c,hm.moveA2 ha,hm.moveA21 hb,hm.moveA12 hc,e⟩

end BasisMap

theorem basisDirect (F : Fontaine p) {x y : ℂ_[p]} {t u : Test p}
    (ht : Fits t x y) (hu : Fits u x y) : direct F t.s 0 = direct F u.s 0 := by
  obtain ⟨M,q,hm⟩ := changeBasis F ht hu
  obtain ⟨N,r,hn⟩ := changeBasis F hu ht
  have h1 := cellTransport F ht hu (J1 F) (by simp) (fun _ => ⟨hm.move1,hn.move1⟩)
  have h2 := cellTransport F ht hu (J2 F) (by simp) (fun _ => ⟨hm.move2,hn.move2⟩)
  have h21 := cellTransport F ht hu (J21 F) (by simp) (fun _ => ⟨hm.move21,hn.move21⟩)
  have h22 := cellTransport F ht hu (J22 F) (by simp) (fun _ => ⟨hm.move22,hn.move22⟩)
  have h12 := cellTransport F ht hu (J12 F) (by simp) (fun _ => ⟨hm.move12,hn.move12⟩)
  have h121 := cellTransport F ht hu (J121 F) (by simp) (fun _ => ⟨hm.move121,hn.move121⟩)
  simp (disch := norm_num) only [direct,h1,h2,h21,h22,h12,h121]

theorem basisBack (F : Fontaine p) {x y : ℂ_[p]} {t u : Test p}
    (ht : Fits t x y) (hu : Fits u x y) : back F t.s = back F u.s := by
  obtain ⟨M,q,hm⟩ := changeBasis F ht hu
  obtain ⟨N,r,hn⟩ := changeBasis F hu ht
  exact congrArg sInf (Set.Subset.antisymm hm.back_subset hn.back_subset)

end
end Global366
#print axioms Global366.BasisMap.back_subset
#print axioms Global366.basisDirect
#print axioms Global366.basisBack
