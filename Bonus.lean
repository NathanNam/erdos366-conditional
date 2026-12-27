import Isolated
import Transport
import QuarticProfile

/-! The positive-weight correction at the binary prime. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

theorem divides {R S : F.A} (hr : R ∈ F.T) (ht : S ∈ F.T)
    (hn : ‖F.atShift j S‖ ≤ ‖F.atShift j R‖) : R ∣ S := by
  apply F.T_dvd hr ht
  rw [F.atShift_T j ht, F.atShift_T j hr, norm_pow, norm_pow] at hn
  exact le_of_pow_le_pow_left₀ (pow_ne_zero _ p.prop.ne_zero) (norm_nonneg _) hn

theorem weighted {R : F.A} {Y : F.A × F.A} (hp : p.val = 2)
    (ht : R ∈ F.T) (hr : VExact p.val (F.atShift j R) x)
    (hc : 0 ≤ c) (hs : VBound p.val s c) (hle : x ≤ c)
    (hk : first F j R s Y = 0) :
    VBound p.val (first F (j+1) R s Y) (min c (2*x+1)) := by
  have hu := small hs hc
  have hn : ‖F.atShift j (F.br j s)‖ ≤ ‖F.atShift j R‖ := by
    rw [F.br_spec j hu, hr]
    exact hs.mono hle
  obtain ⟨T,hT⟩ := divides F j ht (F.br_mem j s) hn
  have h0 : F.atShift j (Y.1 + T*Y.2) = 0 := by
    apply (mul_eq_zero.mp (show F.atShift j R * F.atShift j (Y.1 + T*Y.2) = 0 by
      rw [← map_mul, mul_add, ← mul_assoc, ← hT, map_add, map_mul, map_mul, F.br_spec j hu,
        ← first_eq, hk])).resolve_left hr.ne
  obtain ⟨Z,hz⟩ := F.dvd_of_atShift h0
  have he : first F (j+1) R s Y = (s-s^2)*F.atShift (j+1) Y.2 +
      (F.atShift j R)^2 * F.atShift (j+1) (F.ξ j) * F.atShift (j+1) Z := by
    have h1 := F.br_succ j hu
    have h2 := F.atShift_add_T j 1 ht
    rw [hT, map_mul, congrArg (fun n : ℕ => s ^ n) hp] at h1
    rw [pow_one, congrArg (fun n : ℕ => F.atShift j R ^ n) hp] at h2
    rw [first_eq, eq_sub_of_add_eq hz, map_sub, map_mul, map_mul, ← h1, ← h2]
    ring
  have hx : VBound p.val (F.atShift (j+1) (F.ξ j)) 1 := by
    rw [VBound, F.norm_succ_ξ j]
    exact (vp p).bound
  rw [he]
  exact Pivot93.weighted_next (v:=Fontaine93.depth p) hc hs (lo F _ Y.2) hr.bound hx (lo F _ Z)

theorem second_small {R : F.A} {Y : F.A × F.A}
    (ht : R ∈ F.T) (hr : VExact p.val (F.atShift j R) x)
    (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    (hle : x ≤ c) (hk : first F j R s Y = 0) :
    VBound p.val (second F j R s Y) (min x d) := by
  have hu := small hs hc
  obtain ⟨Z,hZ,hz⟩ := second_eq F j hu hk
  have hS : VBound p.val (F.atShift j (F.br j s)) x := by
    rw [F.br_spec _ hu]
    exact hs.mono hle
  have h := common_factor F j ht (F.br_mem j s) hr.ne hr.bound hS hZ
  rw [hz]
  simpa using h.add_min (hd.mul (lo F j Y.2))

/-- Before restoring the shift the isolated first bound at slot 1
is 2x. The excess remains unchanged on dividing by the common shift. -/
theorem bonusFirst {U : F.A} {Y : F.A × F.A} {w u : ℝ}
    (hp : p.val = 2) (ht : U ∈ F.T) (hr : VExact p.val (F.atShift j U) (w*u/2))
    (hs : VBound p.val s (7/4)) (hw : 0 ≤ w) (hu : u ≤ 2) (hm : 2*(w*u) ≤ 7/4)
    (hk : first F j (U^2) s Y = 0) :
    VBound p.val (first F (j+1) (U^2) s Y)
      (2*(w*u) + max 0 (min 1 (7/4-4*w))) := by
  have hR : VExact p.val (F.atShift j (U^2)) (w*u) := by
    rw [map_pow, sq]
    simpa only [add_halves] using hr.mul hr
  have h := weighted F j hp (F.T.pow_mem ht 2) hR (by norm_num) hs (by linarith) hk
  apply h.mono
  rcases max_choice (0:ℝ) (min 1 (7/4-4*w)) with e|e <;> rw [e]
  · exact le_min (by linarith) (by linarith)
  · linarith [Pivot93.extra (c:=7/4) hw hu]

theorem bonusBoth {U : F.A} {X Y : F.A × F.A} {a b : DualNumber ℂ_[p]} {w u : ℝ}
    (hp : p.val = 2) (ht : U ∈ F.T) (hr : VExact p.val (F.atShift j U) (w*u/2))
    (hs : VBound p.val s (7/4)) (hd : VBound p.val (F.D s) (1/2))
    (hw : 0 ≤ w) (hu : u ≤ 2) (hm : 2*(w*u) ≤ 7/4)
    (hk : first F j (U^2) s X = 0) (ha : Represents F (j+1) U s X a)
    (hb : Represents F (j+1) U s Y b) (h0 : fst b = 0) :
    VBound p.val (fst a * (-snd b))
      (min (2*(w*u)) (1/2) + max 0 (min 1 (7/4-4*w))) := by
  have hu' : VExact p.val (F.atShift (j+1) U) (w*u) := by
    rw [F.atShift_add_T j 1 ht, pow_one, congrArg (fun n : ℕ => F.atShift j U ^ n) hp, sq]
    simpa only [add_halves] using hr.mul hr
  have hR : VExact p.val (F.atShift (j+1) (U^2)) (2*(w*u)) := by
    rw [map_pow, sq, two_mul]
    exact hu'.mul hu'
  obtain ⟨he,hk',he'⟩ := restored F (j+1) ha hb h0
  have h₁ := bonusFirst F j hp ht hr hs hw hu hm hk
  have h₂ := second_small F (j+1) (F.T.pow_mem ht 2) hR (by norm_num) hs hd hm hk'
  have h := h₁.mul h₂
  rw [he,he',mul_mul_mul_comm] at h
  apply (hu'.mul hu').cancel_left
  exact h.mono (by linarith)

theorem bonusPrice (w : ℝ) :
    3/2 * (1/2) * (1/2) * max 0 (min 1 (7/4-4*|w|)) = Profile366.bonus w := by
  unfold Profile366.bonus
  ring
end
end Read366
#print axioms Read366.weighted
#print axioms Read366.second_small
#print axioms Read366.bonusFirst
#print axioms Read366.bonusBoth
#print axioms Read366.bonusPrice
