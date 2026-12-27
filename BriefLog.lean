import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Integer-only logarithm enclosures. Reduce to 1 ≤ n/2^k ≤ 2,
use 15 terms of the odd logarithm series with downward rounding,
and retain three guard digits. -/
namespace Global366.LogTable
open Finset Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

def term (a b i : ℕ) :=
  (2*10^13*a^(2*i+1))/(b^(2*i+1)*(2*i+1))

def block (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => block a b i + term a b i

def P (a b : ℕ) := block a b 15
def raw (n : ℕ) := n.log2*P 1 3 + P (n-2^n.log2) (n+2^n.log2)
def lo (n : ℕ) := raw n / 1000
def hi (n : ℕ) := lo n + 2

private theorem round_bounds (A B : ℕ) (hB : 0 < B) :
    ((A / B : ℕ) : ℝ) ≤ (A:ℝ)/B ∧ (A:ℝ)/B ≤ ((A / B : ℕ) : ℝ)+1 := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  constructor
  · rw [le_div_iff₀ hb]
    exact_mod_cast Nat.div_mul_le_self A B
  · rw [div_le_iff₀ hb]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self (A/B))).le

private theorem term_bounds (a b i : ℕ) (hb : 0 < b) :
    let x := (a:ℝ)/b
    (term a b i:ℝ) ≤ 2*10^13*(x^(2*i+1)/(2*i+1)) ∧
    2*10^13*(x^(2*i+1)/(2*i+1)) ≤ (term a b i:ℝ)+1 := by
  dsimp only [term]
  have h := round_bounds (2*10^13*a^(2*i+1)) (b^(2*i+1)*(2*i+1)) (by positivity)
  have eq : 2*10^13*(((a:ℝ)/b)^(2*i+1)/(2*i+1)) =
      ((2*10^13*a^(2*i+1):ℕ):ℝ)/((b^(2*i+1)*(2*i+1):ℕ):ℝ) := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rwa [eq]

private theorem block_bounds (a b : ℕ) (hb : 0 < b) (k : ℕ) :
    let s := ∑ i ∈ range k, ((a:ℝ)/b)^(2*i+1)/(2*i+1)
    (block a b k:ℝ) ≤ 2*10^13*s ∧ 2*10^13*s ≤ (block a b k:ℝ)+k := by
  dsimp only
  induction k with
  | zero => simp [block]
  | succ i ih =>
    rw [sum_range_succ,block,Nat.cast_add,Nat.cast_succ]
    have h := term_bounds a b i hb
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

private theorem estimate {a b : ℕ} (hb : 0 < b) (ha : 3*a ≤ b) :
    let x := (a:ℝ)/b
    (P a b:ℝ) ≤ 10^13*log ((1+x)/(1-x)) ∧
    10^13*log ((1+x)/(1-x)) ≤ (P a b:ℝ)+16 := by
  let x := (a:ℝ)/b
  have hx : 0 ≤ x := by unfold x; positivity
  have ht : x ≤ 1/3 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [one_mul,mul_comm]
    exact_mod_cast ha
  have hlt : x < 1 := ht.trans_lt (by norm_num)
  have ht' : x^(2*15+1) / (1-x^2) ≤ 1/(2*10^13) := by
    have h2 := pow_le_pow_left₀ hx ht 2
    have h31 := pow_le_pow_left₀ hx ht (2*15+1)
    rw [div_le_div_iff₀ (by linarith only [h2]) (by norm_num)]
    norm_num at h31 ⊢
    linarith only [h2,h31]
  have hl := sum_range_le_log_div hx hlt 15
  have hu := log_div_le_sum_range_add hx hlt 15
  have h := block_bounds a b hb 15
  dsimp only [P]
  change (block a b 15:ℝ) ≤ 10^13*log ((1+x)/(1-x)) ∧
    10^13*log ((1+x)/(1-x)) ≤ (block a b 15:ℝ)+16
  dsimp only [x] at hl hu ht' ⊢
  norm_num only [Nat.cast_ofNat] at h
  constructor <;> linarith only [hl,hu,h.1,h.2,ht']

private theorem reduced (n b : ℕ) (hb : 0 < b) (h₁ : b ≤ n) (h₂ : n ≤ 2*b) :
    (P (n-b) (n+b):ℝ) ≤ 10^13*(log n-log b) ∧
    10^13*(log n-log b) ≤ (P (n-b) (n+b):ℝ)+16 := by
  have hn : 0 < n := by omega
  let x := ((n-b:ℕ):ℝ)/(n+b:ℕ)
  have heq : (1+x)/(1-x) = (n:ℝ)/b := by
    unfold x
    rw [Nat.cast_sub h₁,Nat.cast_add]
    have he : 1-((n:ℝ)-b)/(n+b) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      have hh := (div_eq_iff (by positivity : (n:ℝ)+b ≠ 0)).mp h.symm
      linarith only [hh,show 0 < (b:ℝ) by positivity]
    apply (div_eq_div_iff he (by positivity)).mpr
    field_simp
    ring
  have h := estimate (a:=n-b) (b:=n+b) (by omega) (by omega)
  dsimp only at h
  rw [heq,log_div (by positivity) (by positivity)] at h
  exact h

private theorem two : (P 1 3:ℝ) ≤ 10^13*log 2 ∧ 10^13*log 2 ≤ (P 1 3:ℝ)+16 := by
  simpa using reduced 2 1 (by decide) (by decide) (by decide)

private theorem raw_bounds (n : ℕ) (hn : 0<n) (hn' : n ≤ 384) :
    (raw n:ℝ) ≤ 10^13*log n ∧ 10^13*log n ≤ (raw n:ℝ)+144 := by
  have h₂ : n < 2^n.log2 * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have hk : n.log2 < 9 := (Nat.log2_lt hn.ne').mpr (by omega)
  have hk' : (n.log2:ℝ) ≤ 8 := by exact_mod_cast (show n.log2 ≤ 8 by omega)
  have hlo := mul_le_mul_of_nonneg_left two.1 (Nat.cast_nonneg (α:=ℝ) n.log2)
  have hhi := mul_le_mul_of_nonneg_left two.2 (Nat.cast_nonneg (α:=ℝ) n.log2)
  have h := reduced n (2^n.log2) (by positivity) (Nat.log2_self_le hn.ne') (by omega)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  rw [raw,Nat.cast_add,Nat.cast_mul]
  constructor <;> linarith only [h.1,h.2,hlo,hhi,hk']

theorem bounds (n : ℕ) (hn : 0 < n) (hn' : n ≤ 384) :
    (lo n : ℝ) / 10^10 ≤ Real.log n ∧ Real.log n ≤ (hi n : ℝ) / 10^10 := by
  have h := raw_bounds n hn hn'
  have e : (lo n:ℝ)*1000 ≤ raw n := by
    exact_mod_cast Nat.div_mul_le_self (raw n) 1000
  have f : (raw n:ℝ) ≤ ((lo n:ℝ)+1)*1000 := by
    exact_mod_cast (show raw n ≤ (lo n+1)*1000 by unfold lo; omega)
  rw [hi,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith only [h.1,h.2,e,f]

theorem width (n : ℕ) : hi n - lo n = 2 := by simp [hi]

/-- Kernel evaluation check for all 384 lower endpoints. -/
def checksum : ℕ → ℕ
  | 0 => 0
  | n+1 => checksum n + lo (n+1)

set_option maxRecDepth 4096 in
theorem table_check : checksum 384 = 19049412169959 := by decide +kernel

end Global366.LogTable
#print axioms Global366.LogTable.bounds
#print axioms Global366.LogTable.width
#print axioms Global366.LogTable.table_check
