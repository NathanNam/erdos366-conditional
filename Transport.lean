import Readings

/-! Transport in both directions through the actual common lattice. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

variable (i : ℕ) {q : ℝ}

theorem pgt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt

theorem vp (p : Nat.Primes) : VExact p.val (p.val : ℂ_[p]) 1 := by
  simpa [PadicComplex.coe_eq] using (VExact.self (p:=p.val)).coe

theorem scale_exact {T : F.A} (ht : T ∈ F.T)
    (hq : (p.val:ℝ)^i = q * (p.val:ℝ)^j)
    (ha : VExact p.val (F.atShift j T) c) :
    VExact p.val (F.atShift i T) (q*c) := by
  rw [F.atShift_T j ht] at ha
  rw [F.atShift_T i ht]
  have h := ha.of_pow (pow_ne_zero _ p.prop.ne_zero)
  have hn : 0 < (p.val:ℝ) := by linarith [pgt p]
  convert h.pow (p.val ^ i) using 1
  push_cast
  rw [hq]
  field_simp

theorem scale {T : F.A} (ht : T ∈ F.T)
    (hq : (p.val:ℝ)^i = q * (p.val:ℝ)^j)
    (ha : VBound p.val (F.atShift j T) c) :
    VBound p.val (F.atShift i T) (q*c) := by
  by_cases hh : T = 0
  · rw [hh, map_zero]
    exact VBound.zero
  obtain ⟨u,hu⟩ := VExact.exists (p:=p.val) (F.atShift_T_ne j ht hh)
  have hp : 0 < (p.val:ℝ) := by linarith [pgt p]
  have hq' : 0 < q := pos_of_mul_pos_left (hq ▸ pow_pos hp i) (pow_pos hp j).le
  exact (scale_exact F j i ht hq hu).bound.mono
    (mul_le_mul_of_nonneg_left (hu.bound_iff.mp ha) hq'.le)

theorem moved (hq : (p.val:ℝ)^i = q * (p.val:ℝ)^j)
    (hc : 0 ≤ c) (ha : VBound p.val s c) :
    VBound p.val (F.atShift i (F.br j s)) (q*c) := by
  apply scale F j i (F.br_mem j s) hq
  rwa [F.br_spec _ (small ha hc)]

theorem contact (hq : (p.val:ℝ)^i = q * (p.val:ℝ)^j) (hne : q ≠ 1) :
    VExact p.val (F.atShift i (F.ξ j)) (min 1 q) := by
  have hp := vp p
  have ht : VExact p.val (F.atShift j (F.br j p.val)) 1 := by
    rwa [F.br_spec _ (small hp.bound (by norm_num))]
  have hb := scale_exact F j i (F.br_mem j p.val) hq ht
  rw [mul_one] at hb
  rw [Fontaine.ξ, map_sub, map_natCast]
  exact hp.sub_of_ne hb (Ne.symm hne)

/-- Move any integral coordinate to another slot. No depth sign restriction. -/
theorem transport (hq : (p.val:ℝ)^i = q * (p.val:ℝ)^j) (hne : q ≠ 1)
    {Y : F.A} (ha : VBound p.val (F.atShift j Y) c) :
    VBound p.val (F.atShift i Y) (min (q*c) (min 1 q)) := by
  let T := F.br j (F.atShift j Y)
  have ht : F.atShift j T = F.atShift j Y := F.br_spec _ (F.norm_atShift_le ..)
  obtain ⟨Z,hz⟩ := F.dvd_of_atShift (show F.atShift j (Y-T) = 0 by
    rw [map_sub, ht, sub_self])
  have ht' := scale F j i (F.br_mem j (F.atShift j Y)) hq (show VBound p.val (F.atShift j T) c by rwa [ht])
  rw [show Y = T + F.ξ j * Z by rw [← hz]; ring, map_add, map_mul]
  simpa only [add_zero] using ht'.add_min ((contact F j i hq hne).bound.mul (lo F i Z))

theorem split_first {Y : F.A × F.A} (hs : ‖s‖ ≤ 1)
    (hk : first F j 1 s Y = 0) :
    ∃ Z : F.A, Y.1 + F.br j s * Y.2 = F.ξ j * Z ∧
      second F j 1 s Y = F.atShift j Z + F.D s * F.atShift j Y.2 := by
  simpa using second_eq F j hs hk

/-- d is the nonnegative loss, including the case of integral Ds. -/
def Loss (s : ℂ_[p]) (d : ℝ) : Prop := 0 ≤ d ∧
  VBound p.val (F.D s) (-d) ∧ (d = 0 ∨ VExact p.val (F.D s) (-d))

theorem loss_exists {ℓ : ℝ} (he : 0 ≤ ℓ) (hd : VBound p.val (F.D s) (-ℓ)) :
    ∃ d ≤ ℓ, Loss F s d := by
  by_cases h : F.D s = 0
  · exact ⟨0, he, le_rfl, h.symm ▸ (VBound.zero (K:=ℂ_[p]) (p:=p.val) (a:=-0)), Or.inl rfl⟩
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) h
  have hb := ha.bound_iff.mp hd
  rcases le_total 0 a with h0|h0
  · exact ⟨0,he,le_rfl,ha.bound.mono (by linarith),Or.inl rfl⟩
  · refine ⟨-a,by linarith,by linarith,?_,Or.inr ?_⟩ <;> rw [neg_neg]
    · exact ha.bound
    · exact ha

theorem coefficient {Y : F.A × F.A} (hs : ‖s‖ ≤ 1)
    (hd : Loss F s d) (hk : first F j 1 s Y = 0) :
    VBound p.val (second F j 1 s Y) (-d) := by
  obtain ⟨Z,_,e⟩ := split_first F j hs hk
  rw [e]
  exact ((lo F j Z).mono (neg_nonpos.mpr hd.1)).add (by simpa using hd.2.1.mul (lo F j Y.2))

theorem kernel {Y : F.A × F.A} (hs : ‖s‖ ≤ 1)
    (hd : Loss F s d) (hk : first F j 1 s Y = 0) (hl : second F j 1 s Y = 0) :
    VBound p.val (F.atShift j Y.2) d := by
  obtain ⟨Z,_,e⟩ := split_first F j hs hk
  rcases hd.2.2 with h|h
  · rw [h]
    exact lo F j _
  · apply h.cancel_left
    rw [neg_add_cancel, show F.D s * F.atShift j Y.2 = -F.atShift j Z by linear_combination hl - e]
    exact (lo F j Z).neg

theorem elsewhere {Y : F.A × F.A} {Z : F.A}
    (hZ : Y.1 + F.br j s * Y.2 = F.ξ j * Z) :
    first F i 1 s Y = (s-F.atShift i (F.br j s))*F.atShift i Y.2 +
      F.atShift i (F.ξ j) * F.atShift i Z := by
  rw [first_eq, map_one, one_mul, eq_sub_of_add_eq hZ, map_sub, map_mul, map_mul]
  ring

end
end Read366
#print axioms Read366.transport
#print axioms Read366.contact
#print axioms Read366.loss_exists
#print axioms Read366.kernel
#print axioms Read366.elsewhere
