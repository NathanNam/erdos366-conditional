import Joint

/-! At zero weight: independent nonzero outputs for the successive
readings. Every actual choice of pivot minimizers is such a choice. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Pivot93

abbrev Col := F.A × F.A

def Single (s : ℂ_[p]) (H : Col F → Prop) (a : ℝ) : Prop :=
  ∃ X, H X ∧ VExact p.val (first F j 1 s X) a

def Double (s : ℂ_[p]) (H : Col F → Prop) (a : ℝ) : Prop :=
  ∃ X Y, H X ∧ H Y ∧ first F j 1 s Y = 0 ∧
    VExact p.val (first F j 1 s X * second F j 1 s Y) a

def A2 (s : ℂ_[p]) (a : ℝ) := Double F 0 s (fun _ => True) a

def A21 (s : ℂ_[p]) (a : ℝ) := ∃ u v, A2 F s u ∧
  Single F 1 s (K F 0 s) v ∧ a = u + v/p.val

def A12 (s : ℂ_[p]) (a : ℝ) := ∃ u v, Double F 1 s (fun _ => True) u ∧
  Single F 0 s (K F 1 s) v ∧ a = u/p.val + v

def A22 (s : ℂ_[p]) (a : ℝ) := ∃ u v, A2 F s u ∧
  Double F 1 s (K F 0 s) v ∧ a = u + v/p.val

def A121 (s : ℂ_[p]) (a : ℝ) := ∃ u v w, Double F 1 s (fun _ => True) u ∧
  Single F 0 s (K F 1 s) v ∧
  Single F 2 s (fun Y => K F 1 s Y ∧ first F 0 1 s Y = 0) w ∧
  a = u/p.val + v + w/p.val^2

theorem integralFirst (hs : ‖s‖ ≤ 1) (X : Col F) :
    VBound p.val (first F j 1 s X) 0 := by
  rw [first_eq, map_one, one_mul]
  have hs' : VBound p.val s 0 := by simpa [VBound]
  exact (lo F j X.1).add (by simpa using hs'.mul (lo F j X.2))

theorem start {a : ℝ} {H : Col F → Prop} (hs : ‖s‖ ≤ 1)
    (hd : Loss F s d) (h : Double F j s H a) : -d ≤ a := by
  obtain ⟨X,Y,_,_,hk,ha⟩ := h
  apply ha.bound_iff.mp
  simpa using (integralFirst F j hs X).mul (coefficient F j hs hd hk)

theorem a21 {a ℓ : ℝ} (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (he : d ≤ ℓ) (h : A21 F s a) :
    min 0 (1/p.val-ℓ) ≤ a := by
  obtain ⟨u,v,hu,⟨X,hx,hv⟩,rfl⟩ := h
  refine (pair_next (pgt p).le hc he).trans (add_le_add (start F 0 (small hs hc) hd hu) ?_)
  exact div_le_div_of_nonneg_right (hv.bound_iff.mp (next F 0 hc hs hd hx)) (by positivity)

theorem a12 {a ℓ : ℝ} (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (he : d ≤ ℓ) (h : A12 F s a) :
    (min 1 (c+ℓ)-ℓ)/p.val ≤ a := by
  obtain ⟨u,v,hu,⟨X,hx,hv⟩,rfl⟩ := h
  refine (pair_prev (pgt p).le he).trans (add_le_add ?_ (hv.bound_iff.mp (prev F 0 hc hs hd hx)))
  exact div_le_div_of_nonneg_right (start F 1 (small hs hc) hd hu) (by positivity)

theorem a22 {a ℓ : ℝ} (hp : p.val = 2) (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (he : d ≤ ℓ) (hl : ℓ ≤ 1) (h : A22 F s a) :
    min 0 (1/p.val-ℓ) ≤ a := by
  obtain ⟨u,v,hu,⟨X,Y,hx,hy,hk,hv⟩,rfl⟩ := h
  have hv' := hv.bound_iff.mp ((next F 0 hc hs hd hx).mul
    (fourth F 0 hp (small hs hc) hd (he.trans hl) hy hk))
  rw [add_zero] at hv'
  exact (pair_next (pgt p).le hc he).trans (add_le_add (start F 0 (small hs hc) hd hu)
    (div_le_div_of_nonneg_right hv' (by positivity)))

theorem a121 {a : ℝ} (hp : p.val = 2) (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (he : d ≤ 1) (h : A121 F s a) : triple c d ≤ a := by
  obtain ⟨u,v,w,hu,⟨X,hx,hv⟩,⟨Y,⟨hy,hk⟩,hw⟩,rfl⟩ := h
  have hh := start F 1 (small hs hc) hd hu
  have hi := hv.bound_iff.mp (prev F 0 hc hs hd hx)
  have hj := hw.bound_iff.mp (last F 0 hp hc hs hd he hy hk)
  unfold triple
  rw [hp] at hi ⊢
  norm_num at hi ⊢
  linarith

/-- Lengths in reciprocal base frequency, with normalization 2/R. -/
def binarySum (a b t : ℝ) := 3/2*(4/15*a + b/30 + t/5)
def ternarySum (a b t : ℝ) := 3/2*(4/15*a + b/5 + t/5)

theorem atTwo {a b t ℓ k : ℝ} (hp : p.val = 2)
    (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hl : 0 ≤ ℓ) (he : ℓ ≤ 1) (hd : VBound p.val (F.D s) (-ℓ))
    (ht : ∀ d, 0 ≤ d → d ≤ ℓ → k ≤ triple c d)
    (hx : A22 F s a) (hy : A21 F s b) (hz : A121 F s t) :
    twoEnvelope ℓ k ≤ binarySum a b t := by
  obtain ⟨d,hle,h⟩ := loss_exists F hl hd
  have u := a22 F hp hc hs h hle he hx
  have v := a21 F hc hs h hle hy
  have w := (ht d h.1 hle).trans (a121 F hp hc hs h (hle.trans he) hz)
  rw [hp] at u v
  push_cast at u v
  unfold twoEnvelope binarySum
  linarith

theorem atThree {a b t ℓ : ℝ} (hp : p.val = 3)
    (hs : VBound p.val s (1/2)) (hl : 0 ≤ ℓ) (hd : VBound p.val (F.D s) (-ℓ))
    (hx : A2 F s a) (hy : A21 F s b) (hz : A12 F s t) :
    threeEnvelope ℓ ≤ ternarySum a b t := by
  obtain ⟨d,hle,h⟩ := loss_exists F hl hd
  have u := start F 0 (small hs (by norm_num)) h hx
  have v := a21 F (by norm_num) hs h hle hy
  have w := a12 F (by norm_num) hs h hle hz
  rw [hp] at w v
  push_cast at w v
  unfold threeEnvelope ternarySum
  linarith

theorem binary0 {a b t : ℝ} (hp : p.val = 2)
    (hs : VBound p.val s (3/4)) (hd : VBound p.val (F.D s) (-1))
    (hx : A22 F s a) (hy : A21 F s b) (hz : A121 F s t) :
    -3/32 ≤ binarySum a b t := by
  rw [← zero_rows.1]
  exact atTwo F hp (by norm_num) hs (by norm_num) le_rfl hd (fun _ => triple_zero) hx hy hz

theorem binary3 {a b t : ℝ} (hp : p.val = 2)
    (hs : VBound p.val s (5/4)) (hd : VBound p.val (F.D s) (-(1/2)))
    (hx : A22 F s a) (hy : A21 F s b) (hz : A121 F s t) :
    9/40 ≤ binarySum a b t := by
  rw [← zero_rows.2.1]
  exact atTwo F hp (by norm_num) hs (by norm_num) (by norm_num) hd (fun _ => triple_three) hx hy hz

end
end Read366
#print axioms Read366.binary0
#print axioms Read366.binary3
#print axioms Read366.atThree
