import GainInfinity
import Stability

/-! Stability from the actual Galois slots. Repeated conjugate lines
carry equal multiplicities, obtained below by explicit reindexing of
the inverse automorphisms. The line at infinity receives no mark. -/
namespace Global366.GainLink
open Finset RealLocal Profile366
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {x y u v z : K} {T : Family K}

def slotMass (x y u v : K) : ℝ :=
  (∑ g : K ≃ₐ[ℚ] K, ∫ t in Set.Ioi (0:ℝ),
    (if u * g.symm y = v * g.symm x then orderProfile t else 0) / t^2) /
      (Module.finrank ℚ K : ℝ)

def fiberMass (x y z : K) : ℝ :=
  ∑ g : K ≃ₐ[ℚ] K, if z = g.symm (x/y) then mass else 0

omit [IsGalois ℚ K] in
theorem fiberMass_eq (hz : z ∈ orbitSet x y) : fiberMass x y z = fiberMass x y (x/y) := by
  obtain ⟨τ,rfl⟩ := orbit_mem_iff.mp hz
  let e : (K ≃ₐ[ℚ] K) ≃ (K ≃ₐ[ℚ] K) :=
    { toFun := fun g => τ.symm.trans g
      invFun := fun g => τ.trans g
      left_inv := fun g => by ext a; simp
      right_inv := fun g => by ext a; simp }
  unfold fiberMass
  rw [← Equiv.sum_comp e (fun g => if τ (x/y) = g.symm (x/y) then mass else 0)]
  apply sum_congr rfl
  intro g _
  change (if τ (x/y) = τ (g.symm (x/y)) then mass else 0) = _
  rw [τ.injective.eq_iff]

theorem fiberMass_total (x y : K) :
    (∑ z ∈ orbitSet x y, fiberMass x y z) = (Module.finrank ℚ K : ℝ) * mass := by
  unfold fiberMass
  rw [sum_comm]
  have he (g : K ≃ₐ[ℚ] K) :
      (∑ z ∈ orbitSet x y, if z = g.symm (x/y) then mass else 0) = mass := by
    have hm : g.symm (x/y) ∈ orbitSet x y := orbit_mem_iff.mpr ⟨g.symm,rfl⟩
    simp [hm, -map_div₀]
  simp_rw [he]
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,nsmul_eq_mul]

theorem fiberMass_share (hz : z ∈ orbitSet x y) :
    fiberMass x y z / (Module.finrank ℚ K : ℝ) = mass / (orbitSet x y).card := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
  have hc : ((orbitSet x y).card : ℝ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr ⟨z,hz⟩).ne'
  have hs : (∑ t ∈ orbitSet x y, fiberMass x y t) =
      ∑ _ ∈ orbitSet x y, fiberMass x y z :=
    sum_congr rfl fun _ ht => (fiberMass_eq ht).trans (fiberMass_eq hz).symm
  rw [fiberMass_total, sum_const, nsmul_eq_mul] at hs
  rw [div_eq_div_iff hd hc, mul_comm, ← hs, mul_comm]

theorem slotMass_eq (h : Nonrational x y) (hne : u ≠ 0 ∨ v ≠ 0) :
    slotMass x y u v = lineMarkMass x y u v := by
  have hgy (g : K ≃ₐ[ℚ] K) : g.symm y ≠ 0 :=
    (map_ne_zero_iff g.symm g.symm.injective).mpr h.1
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := hne.resolve_right (not_not.mpr rfl)
    have hm (g : K ≃ₐ[ℚ] K) : u * g.symm y ≠ 0 := mul_ne_zero hu (hgy g)
    simp [slotMass, lineMarkMass, hm]
  have he : slotMass x y u v = fiberMass x y (u/v) / (Module.finrank ℚ K : ℝ) := by
    unfold slotMass fiberMass
    apply congrArg (· / (Module.finrank ℚ K : ℝ))
    apply sum_congr rfl
    intro g _
    have hiff : u * g.symm y = v * g.symm x ↔ u/v = g.symm (x/y) := by
      rw [map_div₀, div_eq_div_iff hv (hgy g), mul_comm v]
    by_cases ht : u/v = g.symm (x/y)
    · simp only [ite_eq_left (hiff.mpr ht), ite_eq_left ht]
      exact order_linear_integral
    · simp [ht, mt hiff.mp ht, -map_div₀]
  rw [he, lineMarkMass]
  by_cases hz : u/v ∈ orbitSet x y
  · rw [ite_eq_left ⟨hv,hz⟩]
    exact fiberMass_share hz
  · have hn (g : K ≃ₐ[ℚ] K) : u/v ≠ g.symm (x/y) :=
      fun heq => hz (orbit_mem_iff.mpr ⟨g.symm,heq.symm⟩)
    simp [fiberMass, hn, hz, -map_div₀]

def SlotStable (x y : K) (T : Family K) : Prop :=
  ∀ u v : K, u ≠ 0 ∨ v ≠ 0 →
    lineFlagMass u v T + slotMass x y u v ≤ (flagMass T + Rsource)/2

theorem slotStable_iff (h : Nonrational x y) : SlotStable x y T ↔ Stable x y T := by
  unfold SlotStable Stable
  rw [Rsource_eq]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun hne => by rw [slotMass_eq h hne]

#print axioms fiberMass_eq
#print axioms fiberMass_total
#print axioms fiberMass_share
#print axioms slotMass_eq
#print axioms slotStable_iff
end
end Global366.GainLink
