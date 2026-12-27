import DetHeight

/-! The projective orbit of a nonrational point has at least two
distinct lines in a finite Galois field. No member is a rational
flag, for any choice of its homogeneous coordinates. -/
namespace Global366
open Fontaine93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {E : Type} [Field E] [NumberField E] {x y z u v : E}

def orbitSet (x y : E) : Finset E :=
  letI := Fintype.ofFinite (E ≃ₐ[ℚ] E)
  Finset.univ.image (fun g : E ≃ₐ[ℚ] E => g (x/y))

theorem orbit_mem_iff : z ∈ orbitSet x y ↔ ∃ g : E ≃ₐ[ℚ] E, g (x/y) = z := by
  simp [orbitSet]

theorem orbit_self (x y : E) : x/y ∈ orbitSet x y :=
  orbit_mem_iff.mpr ⟨AlgEquiv.refl,rfl⟩

theorem orbit_irrational (h : Nonrational x y) (hz : z ∈ orbitSet x y) (a : ℚ) :
    z ≠ (a:E) := by
  obtain ⟨g,rfl⟩ := orbit_mem_iff.mp hz
  intro he
  apply h.2 a
  apply (div_eq_iff h.1).mp
  exact g.injective (he.trans (map_ratCast g a).symm)

theorem orbit_card [IsGalois ℚ E] (h : Nonrational x y) : 2 ≤ (orbitSet x y).card := by
  by_contra! hsmall
  have hsmall' : (orbitSet x y).card ≤ 1 := by omega
  have hfix (g : E ≃ₐ[ℚ] E) : g (x/y) = x/y :=
    Finset.card_le_one_iff.mp hsmall' (orbit_mem_iff.mpr ⟨g,rfl⟩) (orbit_self x y)
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F:=ℚ) (x/y)).mpr hfix
  exact orbit_irrational h (orbit_self x y) a (by simpa using ha.symm)

theorem orbit_nonrational (h : Nonrational x y) (hv : v ≠ 0) (hz : u/v ∈ orbitSet x y) :
    Nonrational u v :=
  ⟨hv,fun a he => orbit_irrational h hz a ((div_eq_iff hv).mpr he)⟩

theorem orbit_no_flag (h : Nonrational x y) (hv : v ≠ 0) (hz : u/v ∈ orbitSet x y)
    (f : Flag) : u*f.j ≠ v*f.i := by
  intro he
  rw [mul_comm u,mul_comm v] at he
  exact det_ne f (orbit_nonrational h hv hz) (sub_eq_zero.mpr he.symm)

theorem orbit_no_ratio (h : Nonrational x y) (hz : z ∈ orbitSet x y)
    (f : Flag) : z ≠ (f.i:E)/f.j := by
  simpa using orbit_irrational h hz ((f.i:ℚ)/f.j)

end
end Global366
#print axioms Global366.orbit_card
#print axioms Global366.orbit_irrational
#print axioms Global366.orbit_no_flag
#print axioms Global366.orbit_no_ratio
