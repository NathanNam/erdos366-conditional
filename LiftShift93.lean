import LiftRead93
import Transport

/-! Rational shifts on the actual quotient, followed by continuity.
The approximation is from the right, including at zero. No irrational
valuation is assigned to an element of the completed field. -/
namespace LiftShift93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Lift93 LiftRead93 Spectral93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)
variable {s : ℂ_[p]} {c d x a : ℝ}

def Realizable (x : ℝ) : Prop :=
  ∃ U ∈ F.T, VExact p.val (F.atShift j U) (x/2)

/-- At slot j use the 2n-th root of p^m as a Teichmüller residue. -/
theorem natural (m n : ℕ) (hn : 0 < n) : Realizable F j (m / (n : ℝ)) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val : ℂ_[p])^m)
    (show 0 < 2*n by omega)
  have h : VExact p.val (z^(2*n)) (m:ℝ) := by
    rw [hz]
    simpa only [mul_one] using (Read366.vp p).pow m
  have ht : VExact p.val z (m/(n:ℝ)/2) := by
    convert h.of_pow (by omega) using 1
    push_cast
    rw [div_div, mul_comm]
  have hu : ‖z‖ ≤ 1 := Read366.small ht.bound (by positivity)
  exact ⟨F.br j z,F.br_mem j z,by rwa [F.br_spec j hu]⟩

theorem rational (q : ℚ) (hq : 0 ≤ q) : Realizable F j q := by
  have hk : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ℝ))
      (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq))
  simpa only [hk,← Rat.cast_def] using natural F j q.num.natAbs q.den q.den_pos

/-- A single choice of U realizes the entire geometric family of slots. -/
theorem simultaneous (q : ℚ) (hq : 0 ≤ q) :
    ∃ U ∈ F.T, ∀ i : ℕ,
      VExact p.val (F.atShift i U) (((p.val : ℝ)^i / (p.val : ℝ)^j)*(q/2:ℝ)) := by
  obtain ⟨U,ht,hu⟩ := rational F j q hq
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  exact ⟨U,ht,fun i => Read366.scale_exact F j i ht
    (div_mul_cancel₀ _ (pow_ne_zero _ hp)).symm hu⟩

/-- If an inequality holds for all realizable shifts then it holds for
continuous extensions on the entire nonnegative half-line. -/
theorem extend {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Ici 0))
    (h : ∀ t : ℝ, 0 ≤ t → Realizable F j t → g t ≤ f t)
    (hx : 0 ≤ x) : g x ≤ f x := by
  by_contra! hn
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousWithinAt_iff.mp ((hg.sub hf) x hx)
    _ (sub_pos.mpr hn)
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show x < x+δ by linarith)
  have hq := hx.trans l.le
  have hb := h q hq (rational F j q (Rat.cast_nonneg.mp hq))
  have hh := hm hq (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)];linarith)
  rw [Real.dist_eq,Pi.sub_apply,Pi.sub_apply,abs_lt] at hh
  linarith

/-- Finite output valuations are allowed on any admissible column.
The choice of a realizing shift can also depend on the output. -/
def One (s : ℂ_[p]) (x a : ℝ) : Prop :=
  ∃ U ∈ F.T, VExact p.val (F.atShift j U) (x/2) ∧
    ∃ X, VExact p.val (res F j (reciprocal F j U (const F j s) X)) a

def Two (s : ℂ_[p]) (x a : ℝ) : Prop :=
  ∃ U ∈ F.T, VExact p.val (F.atShift j U) (x/2) ∧
    ∃ X Y z, reciprocal F j U (const F j s) Y = xi F j * z ∧
      VExact p.val (res F j (reciprocal F j U (const F j s) X) * res F j z) a

theorem one_bound (hs : VBound p.val s c) (h : One F j s x a) :
    min (x/2) (c-x/2) ≤ a := by
  obtain ⟨U,_,hu,X,ha⟩ := h
  have v := LiftRead93.one F j (w:=x) (r:=1) (U:=U) (by simpa using hu) hs X
  simpa only [layerOne,div_one] using ha.bound_iff.mp v

theorem two_bound (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    (h : Two F j s x a) : min x (min d (2*c-x)) ≤ a := by
  obtain ⟨U,ht,hu,X,Y,z,hz,ha⟩ := h
  have v := LiftRead93.two F j (w:=x) (r:=1) ht (by simpa using hu) hc hs hd X Y hz
  simpa only [layerTwo,div_one] using ha.bound_iff.mp v

theorem one_continuous (hs : VBound p.val s c) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0))
    (ho : ∀ t : ℝ, 0 ≤ t → Realizable F j t → One F j s t (f t))
    (hx : 0 ≤ x) : min (x/2) (c-x/2) ≤ f x :=
  extend F j (g:=fun t => min (t/2) (c-t/2)) hf (by fun_prop)
    (fun t h r => one_bound F j hs (ho t h r)) hx

theorem two_continuous (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (ho : ∀ t : ℝ, 0 ≤ t → Realizable F j t → Two F j s t (f t))
    (hx : 0 ≤ x) : min x (min d (2*c-x)) ≤ f x :=
  extend F j (g:=fun t => min t (min d (2*c-t))) hf (by fun_prop)
    (fun t h r => two_bound F j hc hs hd (ho t h r)) hx

/-- Restricting to any subset of outputs includes additional kernel
conditions. Attainment of the infimum is not required. -/
theorem one_inf (hs : VBound p.val s c) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (ho : ∀ t : ℝ, 0 ≤ t → Realizable F j t →
      ∃ S : Set ℝ, (∀ a ∈ S, One F j s t a) ∧ IsGLB S (f t))
    (hx : 0 ≤ x) : min (x/2) (c-x/2) ≤ f x := by
  refine extend F j (g:=fun t => min (t/2) (c-t/2)) hf (by fun_prop) ?_ hx
  intro t h r
  obtain ⟨S,ha,hf'⟩ := ho t h r
  exact hf'.2 (fun _ e => one_bound F j hs (ha _ e))

theorem two_inf (hc : 0 ≤ c) (hs : VBound p.val s c) (hd : VBound p.val (F.D s) d)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (ho : ∀ t : ℝ, 0 ≤ t → Realizable F j t →
      ∃ S : Set ℝ, (∀ a ∈ S, Two F j s t a) ∧ IsGLB S (f t))
    (hx : 0 ≤ x) : min x (min d (2*c-x)) ≤ f x := by
  refine extend F j (g:=fun t => min t (min d (2*c-t))) hf (by fun_prop) ?_ hx
  intro t h r
  obtain ⟨S,ha,hf'⟩ := ho t h r
  exact hf'.2 (fun _ e => two_bound F j hc hs hd (ha _ e))

end
end LiftShift93
#print axioms LiftShift93.natural
#print axioms LiftShift93.rational
#print axioms LiftShift93.simultaneous
#print axioms LiftShift93.extend
#print axioms LiftShift93.one_bound
#print axioms LiftShift93.two_bound
#print axioms LiftShift93.one_continuous
#print axioms LiftShift93.two_continuous
#print axioms LiftShift93.one_inf
#print axioms LiftShift93.two_inf
