import QuarticProfile
namespace Profile366
open Real Weighted93 Spectral93 Set intervalIntegral
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem mono_d {c d e w f : ℝ} (h : d ≤ e) :
    integrated c d w f ≤ integrated c e w f := by
  let a : ℝ := 4/15
  let b : ℝ := 4/5
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  have cont : ContinuousOn (fun r => w/r) [[a,b]] :=
    continuousOn_const.div continuousOn_id (fun _ hx =>
      ne_of_mem_of_not_mem hx (notMem_uIcc_of_lt ha hb))
  have ig (z : ℝ) : IntervalIntegrable (layerTwo c z w) MeasureTheory.volume a b :=
    (cont.inf (continuousOn_const.inf (continuousOn_const.sub cont))).intervalIntegrable
  have l : (∫ r in a..b, layerTwo c d w r) ≤ (∫ r in a..b, layerTwo c e w r) := by
    apply integral_mono_on (by norm_num [a,b]) (ig d) (ig e)
    intro r _
    exact min_le_min le_rfl (min_le_min h le_rfl)
  unfold integrated
  dsimp [a,b] at l
  linarith only [l]

def basic (s : ℝ) : Pair := (s*(5167/12500),s*(5549/20000))
def second : Pair := (18/25,47/100)
def extra : Pair := (21/50,5549/20000)
def nonzero1 (s : ℝ) : Pair := (s*(33961/20000),s*(62427/50000))
def nonzero2 (s : ℝ) : Pair := (s*(53697/25000),s*(40801/25000))

theorem short_base {c d : ℝ} (hc : 0≤c) (hd : c*(2/3)≤d) :
    c*0.54 ≤ integrated c d |(basic c).1| (4/3) := by
  have h := (scaled1 c hc).1
  rw [mul_one] at h
  unfold basic
  dsimp only
  rw [abs_of_nonneg (by positivity)]
  exact (show c*0.54 ≤ integrated c (c*(2/3)) (c*(5167/12500)) (4/3) by
    convert h using 1;ring).trans (mono_d hd)

theorem long_base {c d : ℝ} (hc : 0≤c) (hd : c*(2/3)≤d) :
    c*0.2494 ≤ integrated c d |(basic c).2| 12 := by
  have h := (scaled1 c hc).2
  rw [mul_one] at h
  unfold basic
  dsimp only
  rw [abs_of_nonneg (by positivity)]
  exact (show c*0.2494 ≤ integrated c (c*(2/3)) (c*(5549/20000)) 12 by
    convert h using 1;ring).trans (mono_d hd)

theorem base_pair {c d : ℝ} (hc : 0≤c) (hd : c*(2/3)≤d) :
    c*(0.54+0.2494) ≤ both c d (basic c) := by
  unfold both
  rw [mul_add]
  exact add_le_add (short_base hc hd) (long_base hc hd)

theorem pair_bound : 0.88+0.413 ≤ both 2 1 second := by
  have h := scaled3 1 (by norm_num)
  simp only [one_mul] at h
  unfold both second
  dsimp only
  rw [abs_of_nonneg (by norm_num),abs_of_nonneg (by norm_num)]
  linarith only [h.1,h.2]

theorem rem_one {m : ℝ} (g : 4≤m) :
    m/4*(2.294+1.072) ≤ both m (m-1) (nonzero1 (m/4)) := by
  have hm : 0≤m := by linarith
  have h := scaled6 (m/4) (by positivity)
  rw [show m/4*4=m by ring] at h
  unfold both nonzero1
  dsimp only
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have d : m/4*3 ≤ m-1 := by linarith
  linarith only [h.1.trans (mono_d d),h.2.trans (mono_d d)]

theorem rem_two {m : ℝ} (g : 5≤m) :
    m/5*(2.943+1.396) ≤ both m (m-1) (nonzero2 (m/5)) := by
  have hm : 0≤m := by linarith
  have h := scaled7 (m/5) (by positivity)
  rw [show m/5*5=m by ring] at h
  unfold both nonzero2
  dsimp only
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have d : m/5*4 ≤ m-1 := by linarith
  linarith only [h.1.trans (mono_d d),h.2.trans (mono_d d)]

def ordinaryW (m : ℕ) : Pair :=
  if m%3=0 then basic m else if m%3=1 then nonzero1 (m/4) else nonzero2 (m/5)

theorem at_ordinary (m : ℕ) (hm : m=0 ∨ 3≤m) :
    ordinary m (if m=0 then 0 else both m (m-1:ℝ) (ordinaryW m)/8) := by
  rcases hm with rfl | hm
  · exact .inl ⟨rfl,by norm_num⟩
  have g : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  rw [ite_eq_right (by omega : m≠0)]
  unfold ordinaryW
  split
  next h =>
    exact .inl ⟨h,by linarith only [base_pair (c:=m) (d:=(m:ℝ)-1) (by positivity) (by linarith)]⟩
  split
  next h =>
    exact .inr (.inl ⟨h,by omega,by linarith only [rem_one (m:=m) (by exact_mod_cast (by omega : 4≤m))]⟩)
  exact .inr (.inr ⟨by omega,by omega,by linarith only [rem_two (m:=m) (by exact_mod_cast (by omega : 5≤m))]⟩)

end
end Profile366
#print axioms Profile366.at_ordinary
