import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Coefficient audit. A depth predicate means v(x) ≥ a, so 0 is admitted at
every level. Its rules are hypotheses, not axioms. The lemmas use only the
stated rules and algebra. No model of the Witt ring is constructed here. -/
namespace Jet93
noncomputable section
variable {K : Type*} [Field K]

structure Depth (K : Type*) [Field K] where
  atLeast : K → ℝ → Prop
  weak : ∀ {x a b}, atLeast x a → b ≤ a → atLeast x b
  add : ∀ {x y a}, atLeast x a → atLeast y a → atLeast (x+y) a
  sub : ∀ {x y a}, atLeast x a → atLeast y a → atLeast (x-y) a
  mul : ∀ {x y a b}, atLeast x a → atLeast y b → atLeast (x*y) (a+b)

namespace Depth
variable (v : Depth K)
/-- The only use of an exact valuation here is lower-bounding a quotient. -/
def Exact (x : K) (a : ℝ) := v.atLeast x a ∧
  ∀ {y : K} {b : ℝ}, v.atLeast (x*y) b → v.atLeast y (b-a)

lemma exact_cancel {x y : K} {a b : ℝ} (h : v.Exact x a)
    (hh : v.atLeast (x*y) (a+b)) : v.atLeast y b := by
  simpa using h.2 hh

lemma exact_div {x : K} {a b : ℝ} (h : v.Exact x a) (hx : x ≠ 0)
    {y : K} (hy : v.atLeast y b) : v.atLeast (y/x) (b-a) := by
  apply h.2
  rwa [mul_div_cancel₀ _ hx]

lemma exact_mul {x y : K} {a b : ℝ} (h : v.Exact x a)
    (g : v.Exact y b) : v.Exact (x*y) (a+b) := by
  refine ⟨v.mul h.1 g.1, ?_⟩
  intro z c hc
  rw [mul_assoc] at hc
  exact v.weak (g.2 (h.2 hc)) (by linarith)

lemma sq_exact {x : K} {a : ℝ} (h : v.Exact x a) : v.Exact (x^2) (2*a) := by
  rw [sq,two_mul]
  exact v.exact_mul h h

lemma cubed {x : K} {a : ℝ} (h : v.atLeast x a) : v.atLeast (x^3) (3*a) := by
  rw [pow_succ,sq]
  exact v.weak (v.mul (v.mul h h) h) (by linarith)
end Depth

/-- L x is the logarithmic coefficient Dx/x. The product law is only
assumed modulo integral errors, allowing independent bracket choices. -/
def LogRule (v : Depth K) (L : K → K) :=
  ∀ {x y : K}, x ≠ 0 → y ≠ 0 → v.atLeast (L (x*y) - L x - L y) 0

variable (v : Depth K) (L : K → K)

theorem log_three (hr : LogRule v L) {z : K} (hz : z ≠ 0) :
    v.atLeast (L (z^3)-3*L z) 0 := by
  rw [show z^3=z*z*z by ring]
  have h := v.add (hr (mul_ne_zero hz hz) hz) (hr hz hz)
  convert h using 1
  ring

theorem log_sum (hr : LogRule v L) {W V t Q : K} (hw : W ≠ 0) (hv : V ≠ 0)
    (ht : t ≠ 0) (hq : Q ≠ 0) (rel : W*V^3=Q*t^3) {e : ℝ}
    (he : e ≤ 0) (hQ : v.atLeast (L Q) e) :
    v.atLeast (L W+3*L V-3*L t) e := by
  have h₁ := v.add (hr hw (pow_ne_zero 3 hv)) (log_three v L hr hv)
  have h₂ := v.add (hr hq (pow_ne_zero 3 ht)) (log_three v L hr ht)
  rw [rel] at h₁
  have h := v.add hQ (v.weak (v.sub h₂ h₁) he)
  convert h using 1
  ring

/-- The equation M=(t−3ε)²/(WVt) is encoded without denominators. -/
theorem multiplier (t ε : K) :
    (t+3*ε)*t + 3*(t-ε)*t - 3*(t-ε)*(t+3*ε) = (t-3*ε)^2 := by
  ring

theorem factorization (t X ε : K) (hs : ε^2=1) :
    (t-ε)*(t+3*ε)^3 - 8*(X+ε)*t^3 = t^4 - 8*X*t^3 + 18*t^2 - 27 := by
  linear_combination (18*t^2-27*(ε^2+1))*hs

/-- Common input to all three replacements. In the application, W=t−ε,
V=t+3ε, N=t−3ε and E=L W+3 L V−3 L t.  We use lower bounds on
v(W), v(V), v(t), v(3) and v(E), and the exact depth of N. -/
structure Data (v : Depth K) (L : K → K) (W V t N : K) (h r τ l q e : ℝ) : Prop where
  id : V*t + 3*W*t - 3*W*V = N^2
  wh : v.atLeast W h
  vr : v.atLeast V r
  tt : v.atLeast t τ
  nl : v.Exact N l
  pq : v.atLeast 3 q
  le : v.atLeast (L W+3*L V-3*L t) e

variable {v L} {W V t N : K} {h r τ l q e : ℝ}

theorem substitute_W (p : Data v L W V t N h r τ l q e)
    {b c a : ℝ} (hb : v.atLeast (V*L V-W*L W) b)
    (hc : v.atLeast (t*L t-W*L W) c)
    (h1 : 2*l+a ≤ h+r+τ+e) (h2 : 2*l+a ≤ q+h+τ+b)
    (h3 : 2*l+a ≤ q+h+r+c) : v.atLeast (W*L W) a := by
  have z := v.weak (v.mul (v.mul (v.mul p.wh p.vr) p.tt) p.le) h1
  have x := v.weak (v.mul (v.mul (v.mul p.pq p.wh) p.tt) hb) h2
  have y := v.weak (v.mul (v.mul (v.mul p.pq p.wh) p.vr) hc) h3
  apply v.exact_cancel (v.sq_exact p.nl)
  rw [← p.id]
  convert v.add (v.sub z x) y using 1
  ring

theorem substitute_V (p : Data v L W V t N h r τ l q e)
    {b c a : ℝ} (hb : v.atLeast (V*L V-W*L W) b)
    (hc : v.atLeast (t*L t-V*L V) c)
    (h1 : 2*l+a ≤ h+r+τ+e) (h2 : 2*l+a ≤ r+τ+b)
    (h3 : 2*l+a ≤ q+h+r+c) : v.atLeast (V*L V) a := by
  have z := v.weak (v.mul (v.mul (v.mul p.wh p.vr) p.tt) p.le) h1
  have x := v.weak (v.mul (v.mul p.vr p.tt) hb) h2
  have y := v.weak (v.mul (v.mul (v.mul p.pq p.wh) p.vr) hc) h3
  apply v.exact_cancel (v.sq_exact p.nl)
  rw [← p.id]
  convert v.add (v.add z x) y using 1
  ring

theorem substitute_t (p : Data v L W V t N h r τ l q e)
    {b c a : ℝ} (hb : v.atLeast (t*L t-W*L W) b)
    (hc : v.atLeast (t*L t-V*L V) c)
    (h1 : 2*l+a ≤ h+r+τ+e) (h2 : 2*l+a ≤ r+τ+b)
    (h3 : 2*l+a ≤ q+h+τ+c) : v.atLeast (t*L t) a := by
  have z := v.weak (v.mul (v.mul (v.mul p.wh p.vr) p.tt) p.le) h1
  have x := v.weak (v.mul (v.mul p.vr p.tt) hb) h2
  have y := v.weak (v.mul (v.mul (v.mul p.pq p.wh) p.tt) hc) h3
  apply v.exact_cancel (v.sq_exact p.nl)
  rw [← p.id]
  convert v.add (v.add z x) y using 1
  ring

/-- Covers the close unit root at all odd primes. -/
theorem close_odd {m : ℝ} (p : Data v L W V t N m 0 0 0 q (-1)) (hq : 0 ≤ q)
    (hb : v.atLeast (V*L V-W*L W) 0) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) (m-1) :=
  substitute_W p hb hc (by linarith) (by linarith) (by linarith)

theorem other_large_prime {m : ℝ} (hm : 3 ≤ m)
    (p : Data v L W V t N 0 (m/3) 0 0 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) 0) (hc : v.atLeast (t*L t-V*L V) 0) :
    v.atLeast (V*L V) 0 :=
  substitute_V p hb hc (by linarith) (by linarith) (by linarith)

theorem three_nonunit {m : ℝ} (hm : 3 ≤ m)
    (p : Data v L W V t N 0 (1+m/3) 1 1 1 (-1))
    (hb : v.atLeast (t*L t-W*L W) 0) (hc : v.atLeast (t*L t-V*L V) 0) :
    v.atLeast (t*L t) 0 :=
  substitute_t p hb hc (by linarith) (by linarith) (by linarith)

theorem two_zero (p : Data v L W V t N (3/4) (3/4) 0 (3/4) 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) (3/4)) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) (-1) :=
  substitute_W p hb hc (by norm_num) (by norm_num) (by norm_num)

theorem two_three (p : Data v L W V t N (5/4) (5/4) 0 1 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) (5/4)) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) (-1/2) :=
  substitute_W p hb hc (by norm_num) (by norm_num) (by norm_num)

theorem two_four (p : Data v L W V t N (3/2) (3/2) 0 1 0 0)
    (hb : v.atLeast (V*L V-W*L W) (3/2)) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) 1 :=
  substitute_W p hb hc (by norm_num) (by norm_num) (by norm_num)

theorem two_five (p : Data v L W V t N (7/4) (7/4) 0 1 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) (7/4)) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) (1/2) :=
  substitute_W p hb hc (by norm_num) (by norm_num) (by norm_num)

theorem two_six (p : Data v L W V t N 2 2 0 1 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) 2) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) 1 :=
  substitute_W p hb hc (by norm_num) (by norm_num) (by norm_num)

theorem two_high_deep {m : ℝ}
    (p : Data v L W V t N (m-4) 2 0 1 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) 2) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) (m-5) :=
  substitute_W p hb hc (by linarith) (by linarith) (by linarith)

theorem two_high_other {m : ℝ} (hm : 7 ≤ m)
    (p : Data v L W V t N 2 (m/3) 0 1 0 (-1))
    (hb : v.atLeast (V*L V-W*L W) 2) (hc : v.atLeast (t*L t-W*L W) 0) :
    v.atLeast (W*L W) 1 :=
  substitute_W p hb hc (by linarith) (by linarith) (by linarith)

/-- Abstract integral polynomial rule restricted to four-term relations.
Signs are important when using it for the quartic at 3. -/
def FourRule (v : Depth K) (L : K → K) :=
  ∀ {x y z w : K}, x-y+z-w=0 →
    v.atLeast x 0 → v.atLeast y 0 → v.atLeast z 0 → v.atLeast w 0 →
    v.atLeast (x*L x-y*L y+z*L z-w*L w) 0

theorem scale_four (hr : LogRule v L) (hf : FourRule v L)
    {x y z w u : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hw : w ≠ 0) (hu : u ≠ 0) {a : ℝ}
    (h1 : v.atLeast x a) (h2 : v.atLeast y a) (h3 : v.atLeast z a)
    (h4 : v.atLeast w a) (heu : v.Exact u a)
    (he : x-y+z-w=0) :
    v.atLeast (x*L x-y*L y+z*L z-w*L w) a := by
  have unit {b : K} (hb : v.atLeast b a) : v.atLeast (b/u) 0 := by
    simpa using v.exact_div heu hu hb
  have prod {b : K} (hb : v.atLeast b a) (hn : b ≠ 0) :
      v.atLeast (b*(L b-L u-L (b/u))) a := by
    have j := hr hu (div_ne_zero hn hu)
    rw [mul_div_cancel₀ _ hu] at j
    simpa using v.mul hb j
  have hzero : x/u - y/u + z/u - w/u=0 := by
    rw [← sub_div,← add_div,← sub_div,he,zero_div]
  have p := hf hzero (unit h1) (unit h2) (unit h3) (unit h4)
  have pu : v.atLeast (u*(x/u*L (x/u)-y/u*L (y/u)+z/u*L (z/u)-w/u*L (w/u))) a :=
    by simpa using v.mul heu.1 p
  simp only [mul_sub,mul_add,← mul_assoc,mul_div_cancel₀ _ hu] at pu
  have l := v.add pu (v.sub (v.add (v.sub (prod h1 hx) (prod h2 hy)) (prod h3 hz))
    (prod h4 hw))
  convert l using 1
  linear_combination L u * he

theorem log_two (hr : LogRule v L) {z : K} (hz : z ≠ 0) :
    v.atLeast (L (z^2)-2*L z) 0 := by
  rw [sq]
  convert hr hz hz using 1
  ring

theorem log_four (hr : LogRule v L) {z : K} (hz : z ≠ 0) :
    v.atLeast (L (z^4)-4*L z) 0 := by
  have j := v.add (hr (pow_ne_zero 3 hz) hz) (log_three v L hr hz)
  rw [show z^4=z^3*z by ring]
  convert j using 1
  ring

/-- A separate treatment of nonunit t at 3 when B is divisible by 3,
or neither endpoint is divisible by 3. Here c=8X.  Exact valuation
of the derivative is 3τ in the two cases τ=3/4,1. -/
theorem three_diff (hr : LogRule v L) (hf : FourRule v L)
    {c : K} (ht : t ≠ 0) (hc : c ≠ 0) (h18 : (18:K) ≠ 0)
    (h27 : (27:K) ≠ 0) {χ : ℝ}
    (htau : (τ=3/4 ∧ 1 ≤ χ) ∨ (τ=1 ∧ χ=0))
    (ht₀ : v.atLeast t τ) (hc₀ : v.atLeast c χ) (hu : v.atLeast 18 2)
    (hb : v.Exact 27 3)
    (hdc : v.atLeast (c*L c) 0) (hdu : v.atLeast (18*L 18) 1)
    (hdb : v.atLeast (27*L 27) 3)
    (hF : t^4-c*t^3+18*t^2-27=0)
    (hF' : v.Exact (4*t^3-3*c*t^2+36*t) (3*τ)) :
    v.atLeast (t*L t) 0 := by
  have ht₁ : 3/4 ≤ τ := by rcases htau with h|h <;> linarith
  have ht₂ : τ ≤ 1 := by rcases htau with h|h <;> linarith
  have ht₃ : 3 ≤ χ+3*τ := by rcases htau with h|h <;> linarith
  have t2 : v.atLeast (t^2) (2*τ) := by rw [sq,two_mul]; exact v.mul ht₀ ht₀
  have t3 := v.cubed ht₀
  have t4 : v.atLeast (t^4) 3 := by
    rw [show t^4=t^3*t by ring]
    exact v.weak (v.mul t3 ht₀) (by linarith)
  have ct3 := v.weak (v.mul hc₀ t3) ht₃
  have ut2 : v.atLeast (18*t^2) 3 := v.weak (v.mul hu t2) (by linarith)
  have ga := scale_four hr hf (pow_ne_zero 4 ht) (mul_ne_zero hc (pow_ne_zero 3 ht))
    (mul_ne_zero h18 (pow_ne_zero 2 ht)) h27 h27 t4 ct3 ut2 hb.1 hb hF
  have aa := v.mul t4 (log_four hr ht)
  have bb := v.mul ct3 (v.add (hr hc (pow_ne_zero 3 ht)) (log_three v L hr ht))
  have cc := v.mul ut2 (v.add (hr h18 (pow_ne_zero 2 ht)) (log_two hr ht))
  have hh := v.sub (v.add (v.sub ga (v.weak aa (by linarith))) (v.weak bb (by linarith)))
    (v.weak cc (by linarith))
  have dd := v.mul hdc t3
  have ee := v.mul hdu t2
  have gg := v.add (v.sub (v.add (v.weak hh (show 3*τ+0 ≤ 3 by linarith))
    (v.weak dd (by linarith))) (v.weak ee (by linarith))) (v.weak hdb (by linarith))
  apply v.exact_cancel hF'
  convert gg using 1
  ring

/-- Transfer from the cube to the root even when the residue characteristic
is three. Here q=v(3). -/
theorem cube_transfer (hr : LogRule v L) {U : K} (hU : U ≠ 0)
    (hq : v.Exact 3 q) (hu : v.Exact U h) {a : ℝ} (ha : a ≤ 3*h)
    (hd : v.atLeast (U^3*L (U^3)) a) : v.atLeast (U*L U) (a-q-2*h) := by
  have z := v.sub hd (v.weak (v.mul (v.cubed hu.1) (log_three v L hr hU)) (by linarith))
  apply v.exact_cancel (v.exact_mul hq (v.sq_exact hu))
  rw [show q+2*h+(a-q-2*h) = a by ring]
  convert z using 1
  ring

/-- Factoring a small coordinate times a unit retains a positive lower
bound on its first coefficient, unlike differentiating only modulo O. -/
theorem transfer_unit (hr : LogRule v L) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hvx : v.atLeast x h) (hvy : v.Exact y 0) {a : ℝ} (ha : a ≤ h)
    (hy' : v.atLeast (y*L y) (min 0 a)) (h0 : 0 ≤ h) :
    v.atLeast (x*y*L (x*y)) a ↔ v.atLeast (x*L x) a := by
  have et := v.mul (v.mul hvx hvy.1) (hr hx hy)
  have h1 : a ≤ h + min 0 a := by rw [add_min]; exact le_min (by linarith) (by linarith)
  have bb := v.add (v.weak et (show a ≤ h+0+0 by linarith)) (v.weak (v.mul hvx hy') h1)
  constructor
  · intro hl
    apply v.exact_cancel hvy
    rw [zero_add]
    convert v.sub hl bb using 1
    ring
  · intro hl
    have h2 := v.mul hvy.1 hl
    rw [zero_add] at h2
    convert v.add h2 bb using 1
    ring

end
end Jet93
