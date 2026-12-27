import RealProfile

/-! Integration on the fundamental interval with density u⁻².
Finite-profile measurability allows continuous real shifts on each branch.
The linearity formulas only use the identities on u ≥ 1. -/
namespace Global366.RealLocal
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

def avg (p : Nat.Primes) (f : ℝ → ℝ) : ℝ :=
  ∫ u in Ico (1:ℝ) p.val, f u / u^2

def Good (p : Nat.Primes) (f : ℝ → ℝ) : Prop :=
  IntegrableOn (fun u => f u / u^2) (Ico (1:ℝ) p.val)

theorem good_real (p : Nat.Primes) (f : Pattern → ℝ → ℝ)
    (hf : ∀ a, Continuous (f a)) (w : ℝ) :
    Good p (fun u => f (pattern p u) (u*w)) := by
  exact integrable_pattern p (fun z u => f z (u*w))
    (fun z => (hf z).comp (continuous_id.mul continuous_const))

theorem good_const (p : Nat.Primes) (f : Pattern → ℝ) :
    Good p (fun u => f (pattern p u)) := by
  exact integrable_pattern p (fun z _ => f z) (fun _ => continuous_const)

theorem avg_scale (p : Nat.Primes) (c : ℝ) (f : ℝ → ℝ) :
    avg p (fun u => c*f u) = c*avg p f := by
  unfold avg
  simp_rw [mul_div_assoc]
  exact integral_const_mul _ _

theorem avg_linear {p : Nat.Primes} {f g h : ℝ → ℝ} (a b : ℝ)
    (hg : Good p g) (hh : Good p h)
    (he : ∀ u, 1 ≤ u → f u = a*g u + b*h u) :
    avg p f = a*avg p g + b*avg p h := by
  unfold Good IntegrableOn at hg hh
  unfold avg
  rw [← integral_const_mul, ← integral_const_mul b, ← integral_add (hg.const_mul a) (hh.const_mul b)]
  refine setIntegral_congr_fun measurableSet_Ico ?_
  intro u hu
  dsimp only
  rw [he u hu.1, add_div, mul_div_assoc, mul_div_assoc]

theorem avg_sym {p : Nat.Primes} {f g h k : ℝ → ℝ} (a b : ℝ)
    (hg : Good p g) (hh : Good p h) (hk : Good p k)
    (he : ∀ u, 1 ≤ u → f u = a*(g u - h u/2) + b*k u) :
    avg p f = a*(avg p g - avg p h/2) + b*avg p k := by
  have hd : Good p (fun u => g u - h u/2) := by
    unfold Good IntegrableOn at hg hh ⊢
    simp_rw [sub_div, div_right_comm (h _) 2]
    exact hg.sub (hh.div_const 2)
  have hav : avg p (fun u => g u - h u/2) = avg p g - avg p h/2 := by
    rw [avg_linear 1 (-1/2) hg hh (fun u _ => by ring)]
    ring
  rw [avg_linear a b hd hk he, hav]

#print axioms good_real
#print axioms good_const
#print axioms avg_scale
#print axioms avg_linear
#print axioms avg_sym
end
end Global366.RealLocal
