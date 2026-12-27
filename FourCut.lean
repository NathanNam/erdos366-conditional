import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.ExponentialBounds

/- Convert the prime-gain and archimedean comparisons into integer search bounds.
   No restriction on p other than positivity. In particular p=1 is permitted. -/
namespace FourCut366

open OAI.NumberTheory.Beal.Cyclic Real

noncomputable section
set_option autoImplicit false

def arch : ℝ :=
  log 16/6 + 0.0001 + log 3/2 + max 0 (log 12 + budget (7/2))

def boost (U : ℕ) : ℝ := if Even U then 1.19*log 2 else 0

def bits (U : ℕ) : ℕ := if Even U then 1042 else 1098

def target (x y z w p : ℕ) : ℕ := x^32*y^44*z^55*w^66*p^5

def gain (U T y z w p : ℕ) : ℝ :=
  0.59795 * log U + 0.23479 * log T +
  (0.6146-0.59795)*5 * log y +
  (0.6236-0.59795)*6 * log z +
  (0.62898-0.59795)*7 * log w +
  (0.2622-0.23479)*4 * log p + boost U

theorem cost : arch + log 3 < 3.9458 := by
  unfold arch budget
  beal_num

private theorem adjacent {U T : ℕ} (ht : 0 < T) (near : U ≤ T+1) (big : 2^90 ≤ U) :
    log U ≤ log T + 0.001 := by
  have hu : (0:ℝ) < U := by exact_mod_cast (by omega : 0 < U)
  have pt : (0:ℝ) < T := by exact_mod_cast ht
  have large : (1000:ℝ) ≤ T := by exact_mod_cast (by omega : 1000 ≤ T)
  have ne : (U:ℝ) ≤ T + 1 := by exact_mod_cast near
  have rr : (U:ℝ) / T ≤ 1.001 := (div_le_iff₀ pt).mpr (by linarith only [large,ne])
  have e := log_le_sub_one_of_pos (div_pos hu pt)
  rw [log_div hu.ne' pt.ne'] at e
  linarith only [rr,e]

/-- The scaled coefficients for the five nonnegative logarithms fit the gains. -/
theorem scale {X Y Z W P : ℝ} (x : 0 ≤ X) (y : 0 ≤ Y) (z : 0 ≤ Z)
    (w : 0 ≤ W) (p : 0 ≤ P) :
    0.02075*(32*X+44*Y+55*Z+66*W+5*P) ≤
      (0.59795+0.23479-4/6)*(4*X+5*Y+6*Z+7*W) +
      (0.6146-0.59795)*5*Y + (0.6236-0.59795)*6*Z +
      (0.62898-0.59795)*7*W + (0.2622-0.23479)*4*P := by
  linarith only [x,y,z,w,p]

private theorem scaled {U T x y z w p : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hp : 0 < p)
    (expansion : U=x^4*y^5*z^6*w^7) (close : log U ≤ log T + 0.001) :
    0.02075*log (target x y z w p) + boost U ≤
      gain U T y z w p - 4/6 * log U + 0.23479*0.001 := by
  have scr := scale (log_natCast_nonneg x) (log_natCast_nonneg y)
    (log_natCast_nonneg z) (log_natCast_nonneg w) (log_natCast_nonneg p)
  have eq : log U = 4*log x+5*log y+6*log z+7*log w := by
    rw [expansion]
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    norm_num only [log_pow,Nat.cast_ofNat]
  unfold gain target
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  norm_num only [log_pow,Nat.cast_ofNat]
  linarith only [eq,scr,close]

private theorem margin (U : ℕ) :
    4*3.9458 + 0.23479*0.001 <
      0.02075 * ((bits U:ℝ) * log 2) + boost U := by
  unfold bits boost
  split <;> norm_num only [Nat.cast_ofNat] <;> linarith only [log_two_gt_d9]

/-- G is the mean local gain summed over primes with the logarithmic weights,
    before the separate common-factor correction in the archimedean argument. -/
theorem bound {U T x y z w p : ℕ} {G : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hp : 0 < p)
    (expansion : U=x^4*y^5*z^6*w^7)
    (ht : 0 < T) (near : U ≤ T+1) (big : 2^90 ≤ U)
    (lower : gain U T y z w p ≤ 4*G+4*log 3)
    (upper : G ≤ log U/6 + arch) :
    target x y z w p < 2^bits U := by
  by_contra! high
  have lo : (bits U:ℝ)*log 2 ≤ log (target x y z w p) := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast high)
  have sc := scaled hx hy hz hw hp expansion (adjacent ht near big)
  linarith only [lo,sc,lower,upper,cost,margin U]

end
end FourCut366

#print axioms FourCut366.cost
#print axioms FourCut366.scale
#print axioms FourCut366.bound
