import Jet93

/-! This module reasons about evaluations in the residue field of a
first-order slot, with an abstract depth predicate. It takes the indicated
evaluation and kernel equations as inputs. Scalars are in units v(p)=1. -/
namespace Pivot93
open Jet93
noncomputable section
variable {K : Type*} [Field K] {v : Depth K}

theorem add_lower {x y : K} {a b : ℝ} (hx : v.atLeast x a) (hy : v.atLeast y b) :
    v.atLeast (x+y) (min a b) :=
  v.add (v.weak hx (min_le_left _ _)) (v.weak hy (min_le_right _ _))

theorem sub_lower {x y : K} {a b : ℝ} (hx : v.atLeast x a) (hy : v.atLeast y b) :
    v.atLeast (x-y) (min a b) :=
  v.sub (v.weak hx (min_le_left _ _)) (v.weak hy (min_le_right _ _))

/-- For shifts x=zw we clear the common factor of valuation −x/2.
One assumed identity is the output after the first vanishing reading.
The first two terms give first and second lower bounds *before* subtraction. -/
theorem isolated_small {r s y₁ y₂ z d : K} {x h δ : ℝ}
    (hr : v.atLeast r x) (hs : v.atLeast s h) (hd : v.atLeast d δ)
    (hy₁ : v.atLeast y₁ 0) (hy₂ : v.atLeast y₂ 0) (hz : v.atLeast z 0)
    (hx : x ≤ h) :
    v.atLeast (r*y₁+s*y₂) x ∧ v.atLeast (r*z + d*y₂) (min x δ) := by
  constructor
  · exact v.add (v.weak (v.mul hr hy₁) (by linarith)) (v.weak (v.mul hs hy₂) (by linarith))
  · simpa using add_lower (v.mul hr hz) (v.mul hd hy₂)

theorem isolated_large {r s y₁ y₂ z d : K} {x h δ : ℝ}
    (hr : v.atLeast r x) (hs : v.Exact s h) (hs' : s ≠ 0) (hd : v.atLeast d δ)
    (hy₁ : v.atLeast y₁ 0) (hy₂ : v.atLeast y₂ 0) (hz : v.atLeast z 0)
    (hx : h ≤ x) :
    v.atLeast (r*y₁+s*y₂) h ∧ v.atLeast (s*z - d*(r/s)*y₁) (min h (δ+x-h)) := by
  constructor
  · exact v.add (v.weak (v.mul hr hy₁) (by linarith)) (v.weak (v.mul hs.1 hy₂) (by linarith))
  · have q := v.mul (v.mul hd (v.exact_div hs hs' hr)) hy₁
    have qq := v.weak q (show δ+x-h ≤ δ+(x-h)+0 by linarith)
    simpa using sub_lower (v.mul hs.1 hz) qq

theorem isolated_normalized {x h c d δ : ℝ} (hc : c ≤ h) (hd : d ≤ δ) :
    min (x/2) (c-x/2) ≤ min x h-x/2 ∧
    min x (min d (2*c-x)) ≤
       (if x ≤ h then x + min x δ else h + min h (δ+x-h)) - x := by
  constructor
  · rcases min_choice x h with ha|ha <;> rw [ha]
    · linarith [min_le_left (x/2) (c-x/2)]
    · linarith [min_le_right (x/2) (c-x/2)]
  · have a := min_le_left x (min d (2*c-x))
    have b := (min_le_right x (min d (2*c-x))).trans (min_le_left _ _)
    have e := (min_le_right x (min d (2*c-x))).trans (min_le_right _ _)
    split
    · rcases min_choice x δ with he|he <;> rw [he] <;> linarith
    · rcases min_choice h (δ+x-h) with he|he <;> rw [he] <;> linarith

/-- In the common kernel, if the negative part of v(Ds) is d>0, then
v(Ds)=−d exactly. For d=0 only integrality of Y is needed. -/
theorem double_kernel {y z ds : K} {d : ℝ} (hy : v.atLeast y 0)
    (hz : v.atLeast z 0) (hds : d=0 ∨ v.Exact ds (-d)) (he : z=ds*y) :
    v.atLeast y d := by
  rcases hds with hd|hd
  · rwa [hd]
  · rw [he] at hz
    simpa using hd.2 hz

/-- Move an integral coordinate between slots with frequency ratio q.
The inputs are obtained by subtracting the bracket of the source value.
b is the target evaluation of that bracket. ξ is the target evaluation of
the source kernel generator. -/
theorem transport {b ξ z y : K} {q a : ℝ} (hb : v.atLeast b (q*a))
    (hξ : v.atLeast ξ (min 1 q)) (hz : v.atLeast z 0) (he : y=b+ξ*z) :
    v.atLeast y (min (q*a) (min 1 q)) := by
  rw [he]
  simpa using add_lower hb (v.mul hξ hz)

/-- After the double slot vanishes, the simple reading at another slot
has these two terms. This also handles later restrictions of the kernel. -/
theorem forward {s b y ξ z : K} {p c d : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hs : v.atLeast s c) (hb : v.atLeast b (p*c))
    (hy : v.atLeast y (min (p*d) (min 1 p))) (hξ : v.atLeast ξ 1) (hz : v.atLeast z 0) :
    v.atLeast ((s-b)*y + ξ*z) (min 1 (c+min 1 (p*d))) := by
  have hpc : c ≤ p*c := by nlinarith
  rw [min_eq_left hp,min_comm (p*d)] at hy
  have h := add_lower (v.mul (v.sub hs (v.weak hb hpc)) hy) (v.mul hξ hz)
  rwa [add_zero,min_comm (c+_)] at h

theorem fourth_reading {u ds y : K} {d : ℝ} (hd : 0 ≤ d) (he : d ≤ 1)
    (hu : v.atLeast u 0) (hs : v.atLeast ds (-d))
    (hy : v.atLeast y (min (2*d) (min 1 2))) :
    v.atLeast (u+ds*y) 0 := by
  have ht := v.weak hy (show d ≤ min (2*d) (min 1 2) by simp only [le_min_iff]; constructor <;> first | linarith | constructor <;> linarith)
  exact v.add hu (v.weak (v.mul hs ht) (by linarith))

theorem backward {s b y ξ z : K} {p c d : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (hs : v.atLeast s c) (hb : v.atLeast b (c/p))
    (hy : v.atLeast y (min (d/p) (min 1 (1/p)))) (hξ : v.atLeast ξ (1/p))
    (hz : v.atLeast z 0) :
    v.atLeast ((s-b)*y + ξ*z) (min 1 (c+d)/p) := by
  have hpp : 0 < p := by linarith
  have hpc : c/p ≤ c := (div_le_iff₀ hpp).mpr (by nlinarith)
  have h0 := v.mul (v.sub (v.weak hs hpc) hb) hy
  apply v.add (v.weak h0 ?_) (v.weak (v.mul hξ hz) ?_)
  · have hu : 1/p ≤ 1 := by rw [div_le_iff₀ hpp]; linarith
    rw [min_eq_right hu,add_min]
    apply le_min
    · rw [← add_div]; exact div_le_div_of_nonneg_right (min_le_right _ _) hpp.le
    · linarith [div_nonneg hc hpp.le,div_le_div_of_nonneg_right (min_le_left 1 (c+d)) hpp.le]
  · rw [add_zero]; exact div_le_div_of_nonneg_right (min_le_left _ _) hpp.le

/-- Slot 0 also vanishes after the middle double slot at p=2.
This is the extra lower bound on Z prior to transporting it to slot 2. -/
theorem backward_kernel {s b y ξ z : K} {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    (hs : v.atLeast s c) (hb : v.atLeast b (c/2))
    (hy : v.atLeast y (min (d/2) (min 1 (1/2)))) (hξ : v.Exact ξ (1/2))
    (hz : v.atLeast z 0) (hk : (s-b)*y+ξ*z=0) :
    v.atLeast z (max 0 ((c+d-1)/2)) := by
  have hy' := v.weak hy (show d/2 ≤ min (d/2) (min 1 (1/2)) by
      simp only [le_min_iff]; exact ⟨le_rfl,by constructor <;> linarith⟩)
  have hs' := v.mul (v.sub (v.weak hs (show c/2 ≤ c by linarith)) hb) hy'
  have hz₁ : v.atLeast (ξ*z) (c/2+d/2) := by
    have hzero : v.atLeast (0:K) (c/2+d/2) := by simpa using v.sub hs' hs'
    rw [show ξ*z=0-(s-b)*y by rw [← hk]; ring]
    exact v.sub hzero hs'
  rcases max_choice (0:ℝ) ((c+d-1)/2) with h|h <;> rw [h]
  · exact hz
  · exact v.weak (hξ.2 hz₁) (by linarith)

def lastBound (c d : ℝ) := min (c+min 1 (2*d)) (1+min 1 (2*max 0 (c+d-1)))
def triple (c d : ℝ) := -d/2+min 1 (c+d)/2+lastBound c d / 4

theorem last_reading {s b y ξ z : K} {c d : ℝ} (hc : 0 ≤ c)
    (hs : v.atLeast s c) (hb : v.atLeast b (2*c))
    (hy : v.atLeast y (min (2*d) (min 1 2))) (hξ : v.atLeast ξ 1)
    (hz : v.atLeast z (min (4*max 0 ((c+d-1)/2)) (min 1 4))) :
    v.atLeast ((s-b)*y + ξ*z) (lastBound c d) := by
  rw [min_eq_left (by norm_num : (1:ℝ) ≤ 2),min_comm (2*d)] at hy
  rw [min_eq_left (by norm_num : (1:ℝ) ≤ 4),min_comm (4*_)] at hz
  have h := add_lower (v.mul (v.sub hs (v.weak hb (show c ≤ 2*c by linarith))) hy)
    (v.mul hξ hz)
  unfold lastBound
  rw [show 4*max 0 ((c+d-1)/2)=2*max 0 (c+d-1) by
    rcases le_total 0 (c+d-1) with he | he
    · rw [max_eq_right he, max_eq_right (show 0 ≤ (c+d-1)/2 by linarith)]; ring
    · rw [max_eq_left he, max_eq_left (show (c+d-1)/2 ≤ 0 by linarith)]; ring] at h
  exact h

/-- The extra gain at 2 for the exponent-five row. -/
theorem weighted_next {s y r ξ z : K} {x c : ℝ} (hc : 0 ≤ c)
    (hs : v.atLeast s c) (hy : v.atLeast y 0) (hr : v.atLeast r x)
    (hξ : v.atLeast ξ 1) (hz : v.atLeast z 0) :
    v.atLeast ((s-s^2)*y+r^2*ξ*z) (min c (2*x+1)) := by
  rw [sq,sq]
  have hp := v.sub hs (v.weak (v.mul hs hs) (by linarith))
  have hh := add_lower (v.mul hp hy) (v.mul (v.mul (v.mul hr hr) hξ) hz)
  simpa only [add_zero,two_mul] using hh

theorem triple_zero {d : ℝ} (hd : 0 ≤ d) (he : d ≤ 1) : 7/16 ≤ triple (3/4) d := by
  unfold triple lastBound
  have hz := le_max_left 0 (3/4+d-1)
  have hu := le_max_right 0 (3/4+d-1)
  rcases le_total d (1/4) with hx|hx
  · rw [min_eq_right (show 3/4+d ≤ 1 by linarith)]
    have hb : (3:ℝ)/4 ≤ min (3/4 + min 1 (2*d)) (1+min 1 (2*max 0 (3/4+d-1))) := by
      simp only [add_min,le_min_iff]; constructor <;> constructor <;> linarith
    linarith
  · rw [min_eq_left (show 1 ≤ 3/4+d by linarith)]
    have hb : 2*d-1/4 ≤ min (3/4 + min 1 (2*d)) (1+min 1 (2*max 0 (3/4+d-1))) := by
      simp only [add_min,le_min_iff]; constructor <;> constructor <;> linarith
    linarith

theorem triple_three {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 1/2) : 3/4 ≤ triple (5/4) d := by
  unfold triple lastBound
  have hu := le_max_right 0 (5/4+d-1)
  have hb : 1+2*d ≤ min (5/4 + min 1 (2*d)) (1+min 1 (2*max 0 (5/4+d-1))) := by
    simp only [add_min,le_min_iff]; constructor <;> constructor <;> linarith
  rw [min_eq_left (show 1 ≤ 5/4+d by linarith)]
  linarith

theorem pair_next {p c d ℓ : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hd : d ≤ ℓ) :
    min 0 (1/p-ℓ) ≤ -d + min 1 (c+min 1 (p*d))/p := by
  have hpp : 0 < p := by linarith
  rw [← sub_le_iff_le_add',le_div_iff₀ hpp,add_min]
  have hi := min_le_left 0 (1/p-ℓ)
  have hj := min_le_right 0 (1/p-ℓ)
  have hu : (min 0 (1/p-ℓ) - -d)*p ≤ 1 := by
    rw [← le_div_iff₀ hpp]; linarith
  apply le_min hu
  apply le_min (by linarith)
  nlinarith

theorem pair_prev {p c d ℓ : ℝ} (hp : 1 ≤ p) (hd : d ≤ ℓ) :
    (min 1 (c+ℓ)-ℓ)/p ≤ -d/p + min 1 (c+d)/p := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  rw [add_min]
  apply le_min <;> linarith [min_le_left 1 (c+ℓ),min_le_right 1 (c+ℓ)]

def twoEnvelope (ℓ t : ℝ) :=
  3/2*((4/15+1/30)*min 0 (1/2-ℓ)+t/5)
def threeEnvelope (ℓ : ℝ) :=
  3/2*(-4/15*ℓ+min 0 (1/3-ℓ)/5+(min 1 (1/2+ℓ)-ℓ)/15)

theorem zero_rows :
    twoEnvelope 1 (7/16) = -3/32 ∧ twoEnvelope (1/2) (3/4) = 9/40 ∧
    threeEnvelope 1 = -3/5 ∧ threeEnvelope (7/6) = -11/15 ∧
    threeEnvelope (1/2) = -1/5 ∧
    (threeEnvelope (1/2)+3*threeEnvelope (7/6))/4 = -3/5 := by
  norm_num [twoEnvelope,threeEnvelope,min_def]

theorem extra {c w u : ℝ} (hw : 0 ≤ w) (hu : u ≤ 2) :
    min 1 (c-4*w) ≤ min c (2*(w*u)+1)-(w*u)-(w*u) := by
  have h := min_le_left 1 (c-4*w)
  have k := min_le_right 1 (c-4*w)
  rcases min_choice c (2*(w*u)+1) with he|he <;> rw [he] <;> nlinarith

theorem average_extra :
    (3:ℝ)/2 * (1/2) * (1/2) *
    ((min 1 (7/4-4*0.42)+min 1 (7/4-4*0.27745))/2) = 0.1331625 := by
  norm_num [min_def]

end
end Pivot93
