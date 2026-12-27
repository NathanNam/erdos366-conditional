import DirectComparison
import Mathlib.Analysis.Convex.Slope

/-! Above 3 the isolated exact price is concave on each fitted line.
    A grid maximum is therefore certified by comparing its immediate
    neighbors, even with ties or when the maximum is at a boundary. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset intervalIntegral
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable {x y : E} {v : PPlace E p.val} {t u : Test p}

private theorem concave_single (c : ℝ) : ConcaveOn ℝ Set.univ (G c) := by
  have hl : ConcaveOn ℝ Set.univ (fun x : ℝ => x/2) := by
    refine ⟨convex_univ,?_⟩
    intro a _ b _ u v _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have hr : ConcaveOn ℝ Set.univ (fun x : ℝ => c-x/2) := by
    refine ⟨convex_univ,?_⟩
    intro a _ b _ u v _ _ he
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination c*he)
  exact hl.inf hr

private theorem concave_double (c d : ℝ) : ConcaveOn ℝ Set.univ (H c d) :=
  (concaveOn_id convex_univ).inf ((concaveOn_const d convex_univ).inf
    ((concaveOn_const (2*c) convex_univ).sub (convexOn_id convex_univ)))

private theorem integrated_concave {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    {f : ℝ → ℝ} (hc : Continuous f) (hf : ConcaveOn ℝ Set.univ f) :
    ConcaveOn ℝ Set.univ (fun w => ∫ r in l..u, f (w/r)) := by
  refine ⟨convex_univ,?_⟩
  intro a _ b _ s t hs ht he
  simp only [smul_eq_mul]
  have cint (z : ℝ) : ContinuousOn (fun r => f (z/r)) (Set.uIcc l u) :=
    hc.comp_continuousOn (continuousRatio z hl (hl.trans_le hlu))
  have hi (z w : ℝ) :
      IntervalIntegrable (fun r => w*f (z/r)) MeasureTheory.volume l u :=
    (continuousOn_const.mul (cint z)).intervalIntegrable
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi a s) (hi b t)]
  apply integral_mono_on hlu ((hi a s).add (hi b t)) (cint _).intervalIntegrable
  intro r _
  have key := hf.2 (Set.mem_univ (a/r)) (Set.mem_univ (b/r)) hs ht he
  simp only [smul_eq_mul] at key
  rw [add_div,mul_div_assoc,mul_div_assoc]
  exact key

theorem grid_bands_concave (c d : ℝ) :
    ConcaveOn ℝ Set.univ (bands (G c) (H c d)) := by
  have hc : Continuous (G c) := by unfold G; fun_prop
  have hd : Continuous (H c d) := by unfold H; fun_prop
  exact ((integrated_concave (l:=1/5) (u:=4/15) (by norm_num) (by norm_num) hc (concave_single c)).add
    (integrated_concave (l:=4/15) (u:=4/5) (by norm_num) (by norm_num) hd (concave_double c d))).add
    (integrated_concave (l:=4/5) (u:=1) (by norm_num) (by norm_num) hc (concave_single c))

theorem grid_trial_concave (hp : 5 ≤ p.val) (h : Nonrational x y)
    (hf : Fits t (atPlace p v x) (atPlace p v y)) :
    ConcaveOn ℝ (Set.Ici 0) (trial t) := by
  obtain ⟨c,hc,_⟩ := contact_depth (a:=t.f) h hf (by rw [sameLine,mul_comm])
  have hc0 := hc.bound_iff.mp hf.1.choose_spec.2.1
  let F := prism p
  obtain ⟨d,hd,he⟩ : ∃ d, VBound p.val (F.D t.s) d ∧ (d = c ∨ VExact p.val (F.D t.s) d) := by
    by_cases h : F.D t.s = 0
    · exact ⟨c,by rw [h]; exact VBound.zero,Or.inl rfl⟩
    obtain ⟨d,hd⟩ := VExact.exists (p:=p.val) h
    exact ⟨d,hd.bound,Or.inr hd⟩
  refine ⟨convex_Ici _,?_⟩
  intro a ha b hb s r hs hr hsum
  have hsr := add_nonneg (mul_nonneg hs (show 0 ≤ a from ha)) (mul_nonneg hr (show 0 ≤ b from hb))
  simp only [trial,smul_eq_mul,largeExact (prism p) hp hc0 hc (show 0 ≤ a from ha) hd he,
    largeExact (prism p) hp hc0 hc (show 0 ≤ b from hb) hd he,largeExact (prism p) hp hc0 hc hsr hd he]
  have hh := (grid_bands_concave c d).2 (Set.mem_univ a) (Set.mem_univ b) hs hr hsum
  simp only [smul_eq_mul] at hh
  linarith only [mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg p.val)]

/-- Compare a node only to neighbors inside [0,c]. -/
def GridPeak (f : ℝ → ℝ) (N : ℕ) (c : ℝ) (k : ℕ) : Prop :=
  (k:ℝ)/N ≤ c ∧
  (0 < k → f (((k-1:ℕ):ℝ)/N) ≤ f ((k:ℝ)/N)) ∧
  (((k+1:ℕ):ℝ)/N ≤ c → f (((k+1:ℕ):ℝ)/N) ≤ f ((k:ℝ)/N))

theorem grid_peak_iff {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {N : ℕ}
    (hN : 0 < N) {c : ℝ} {k : ℕ} :
    GridPeak f N c k ↔ (k:ℝ)/N ≤ c ∧ ∀ j : ℕ, (j:ℝ)/N ≤ c → f ((j:ℝ)/N) ≤ f ((k:ℝ)/N) := by
  let g : ℕ → ℝ := fun j => (j:ℝ)/N
  have rise : StrictMono g := by
    intro i j h
    exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity : (0:ℝ) < N)
  have nonneg (j : ℕ) : g j ∈ Set.Ici (0:ℝ) := by
    change 0 ≤ (j:ℝ)/N
    positivity
  constructor
  · rintro ⟨hk,hl,hr⟩
    refine ⟨hk,?_⟩
    intro j hj
    change f (g j) ≤ f (g k)
    rcases lt_trichotomy j k with h|rfl|h
    · have ha : f (g (k-1)) ≤ f (g k) := hl (by omega)
      rcases lt_or_eq_of_le (show j ≤ k-1 by omega) with hh|rfl
      · have hu := rise (show k-1 < k by omega)
        have hv := rise hh
        have hsec := hf.slope_anti_adjacent (nonneg j) (nonneg k) hv hu
        have hdiv := (div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hu).le).trans hsec
        exact (sub_nonneg.mp ((le_div_iff₀ (sub_pos.mpr hv)).mp hdiv |>.trans' (by simp))).trans ha
      · exact ha
    · exact le_rfl
    · have ha : f (g (k+1)) ≤ f (g k) := hr ((rise.monotone h).trans hj)
      rcases lt_or_eq_of_le (show k+1 ≤ j from h) with hh|rfl
      · have hu := rise (show k < k+1 by omega)
        have hv := rise hh
        have hsec := hf.slope_anti_adjacent (nonneg k) (nonneg j) hu hv
        have hdiv := hsec.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (sub_pos.mpr hu).le)
        exact (sub_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr hv)).mp hdiv)).trans ha
      · exact ha
  · rintro ⟨hk,hmax⟩
    exact ⟨hk,fun _ => hmax _ ((rise.monotone (Nat.sub_le _ _)).trans hk),hmax (k+1)⟩

theorem grid_peak_exists {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) {N : ℕ}
    (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) : ∃ k, GridPeak f N c k := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let L := Finset.range (⌊c*N⌋₊ + 1)
  have mem (j : ℕ) : j ∈ L ↔ (j:ℝ)/N ≤ c := by
    rw [div_le_iff₀ hn,← Nat.le_floor_iff (mul_nonneg hc hn.le)]
    exact Finset.mem_range.trans Nat.lt_succ_iff
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image L (fun j => f ((j:ℝ)/N))
    ⟨0,(mem 0).mpr (by simpa)⟩
  exact ⟨k,(grid_peak_iff hf hN).mpr ⟨(mem k).mp hk,fun j hj => hm j ((mem j).mpr hj)⟩⟩

/-- On a short line, comparing to the two adjacent grid points suffices
    even when another integral basis completes the same first row. -/
theorem grid_line_peak_iff (hp : 5 ≤ p.val) (h : Nonrational x y)
    (hf : Fits t (atPlace p v x) (atPlace p v y)) (hs : flagHeight t.f < Bsource/2)
    {c : ℝ} (hc : VExact p.val t.s c) {N k : ℕ} (hN : 0 < N) :
    GridPeak (trial t) N c k ↔ (k:ℝ)/N ≤ c ∧
      ∀ u : Test p, Fits u (atPlace p v x) (atPlace p v y) →
      sameLine t.f u.f → permitted u → (∃ j : ℕ, u.w=(j:ℝ)/N) →
      net u ≤ trial t ((k:ℝ)/N) := by
  rw [grid_peak_iff (grid_trial_concave hp h hf) hN]
  apply and_congr_right
  intro _
  constructor
  · intro hm u hu hl ha hw
    have hcap : u.w ≤ c := by
      rcases ha with hz|⟨_,d,hd,hle⟩
      · rw [hz]
        exact hc.bound_iff.mp hf.1.choose_spec.2.1
      · obtain ⟨e,he,heq⟩ := contact_depth (a:=t.f) h hf (mul_comm _ _)
        obtain ⟨g,hg,hge⟩ := contact_depth h hu hl
        rw [ite_eq_left hp] at hle
        rw [he.unique hc] at heq
        rw [hg.unique hd,heq] at hge
        have hlp := Real.log_pos (show (1:ℝ) < p.val by exact_mod_cast p.prop.one_lt)
        rw [mul_right_cancel₀ hlp.ne' hge]
        exact hle
    obtain ⟨j,hj⟩ := hw
    rw [net,fitted_direct hu,← basisSameFn (prism p) hf hu hl,← same_height hl,hj]
    rw [hj] at hcap
    exact hm j hcap
  · intro hm j hj
    let U := chooseWeight t ((j:ℝ)/N)
    have hu : Fits U (atPlace p v x) (atPlace p v y) :=
      ⟨hf.1,by dsimp [U,chooseWeight]; positivity,by simp [U,chooseWeight]⟩
    have ha : permitted U := Or.inr ⟨hs,c,hc,by rw [ite_eq_left hp]; exact hj⟩
    exact hm U hu (mul_comm _ _) ha ⟨j,rfl⟩

end
end Global366
#print axioms Global366.grid_bands_concave
#print axioms Global366.grid_trial_concave
#print axioms Global366.grid_peak_iff
#print axioms Global366.grid_peak_exists
#print axioms Global366.grid_line_peak_iff
