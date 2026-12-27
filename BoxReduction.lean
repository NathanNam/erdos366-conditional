import BoxMaximum
import CoverSparsePair

/-! The original comparison has an absolute reserve. On this support
the loss from all grid roundings together is less than 7/10000.
Only a single sum of independent local grid maxima must be estimated. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

variable {x y : E} {S : Finset Nat.Primes} {T : Family E}

def allowance (h : ℝ) : ℝ := max 0 (0.2448 * (h - 3.14))
def boxTarget (S : Finset Nat.Primes) (x y : E) : ℝ :=
  Target x y S + allowance (height S x y) + 1/1100

theorem relaxed_three (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 3) (hh : 5.2 ≤ height S x y) :
    gain S T ≤ boxTarget S x y := by
  obtain ⟨L,hc,hl⟩ := hs
  let M := L.filter fun f => flagHeight f < Bsource/2
  have hM : Covers S T M := covers_short ht hc
  rw [boxTarget,allowance]
  by_cases he : ∀ f ∈ M, f.form = 1
  · have h := sum_mixed hn ht (HexContacts.trio_covers hM he)
    have hr := HexContacts.trio_rate hn S
    rw [height_eq S ho] at hr
    unfold Target mass
    linarith only [hr,h,charge_upper,Spectral93.log_three.1,hh,
      le_max_right (0:ℝ) (0.2448 * (height S x y - 3.14))]
  push Not at he
  have h := sparse_three_mixed hn ho ht hM (fun _ hf => (mem_filter.mp hf).2)
    ((card_filter_le ..).trans hl) he (by linarith only [hh])
  linarith only [h,le_max_left (0:ℝ) (0.2448 * (height S x y - 3.14))]

theorem box_control_delta {d : ℝ} (hd0 : 0 ≤ d) (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hl : ∑ p ∈ S, Real.log p.val ≤ 266)
    (hd : Module.finrank ℚ E ≤ 10368) (hh : projective x y ≤ 15)
    (hb : boxSum S x y ≤ Target x y S + d) :
    gain S T ≤ Target x y S + d + 0.00035 := by
  obtain ⟨U,hu,hg⟩ := grid_approx_numeric hn ht mesh (by decide)
  have ha : admissible S x y U := fun p hp v => (hu p hp v).1
  have hp : ∀ p ∈ S, ∀ v, permitted (U p v) := fun p h v => (hu p h v).2.1
  have he : gain S T ≤ gain S U + 0.00035 := by
    refine hg.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1.36 / (mesh:ℝ))).trans ?_
    norm_num [mesh]
  by_cases hf : gain S U ≤ Target x y S
  · linarith only [he,hf,hd0]
  have bound := spent_bound hn ho ha hp hh (lt_of_not_ge hf)
  have hu' : BoxFamily S x y U := by
    intro q hq v
    obtain ⟨fit,perm,ord,k,e⟩ := hu q hq v
    have hk := weight_bound ha hd bound hq v
    rw [e,div_lt_iff₀ (by norm_num [mesh] : 0 < (mesh:ℝ))] at hk
    refine ⟨fit,perm,ord,k,?_,e⟩
    rw [mesh, Nat.cast_pow,Nat.cast_ofNat,← pow_add] at hk
    exact_mod_cast hk
  obtain ⟨V,_,hv,hmax⟩ := grid_maximum hn S
  linarith only [he,hmax U hu',hv,hb]

theorem box_control (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hl : ∑ p ∈ S, Real.log p.val ≤ 266)
    (hd : Module.finrank ℚ E ≤ 10368) (hh : projective x y ≤ 15)
    (hb : boxSum S x y ≤ boxTarget S x y) :
    gain S T ≤ Target x y S + 1/600 + allowance (height S x y) := by
  rw [boxTarget,add_assoc] at hb
  have he := box_control_delta (add_nonneg (le_max_left ..) (by norm_num)) hn ho ht hl hd hh hb
  unfold allowance; linarith only [he]

theorem full_extension (hn : Nonrational x y) (ho : Off S x y) (ht : BoxFamily S x y T) :
    ∃ U : Family E, allowed x y U ∧ (∀ p ∈ S, U p = T p) ∧
      (∀ p ∉ S, ∀ v, (U p v).w = 0) ∧ gain S T ≤ score U + Profile366.contact/2 := by
  have ex (p : Nat.Primes) (v : PPlace E p.val) :
      ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧ permitted t ∧
       (p ∈ S → t=T p v) ∧ (p ∉ S → t.w=0 ∧ 0 ≤ net t) := by
    by_cases hp : p ∈ S
    · exact ⟨_,(ht p hp v).1,(ht p hp v).2.1,fun _ => rfl,fun h => (h hp).elim⟩
    obtain ⟨t,hf,hw,hg⟩ := free_gain (ho p hp v) (cells _)
    exact ⟨t,hf,Or.inl hw,fun h => (hp h).elim,fun _ => ⟨hw,hg⟩⟩
  choose U hu using ex
  have h0 : ∀ p ∉ S, ∀ v, (U p v).w = 0 := fun p h v => ((hu p v).2.2.2 h).1
  have he : ∀ p ∈ S, U p = T p := fun p h => funext (fun v => (hu p v).2.2.1 h)
  have hs := score_sum (T:=U) hn ⟨fun p v => (hu p v).1,S,h0⟩
  have hpos (p : Nat.Primes) (hp : p ∉ S) : 0 ≤ netAt U p :=
    sum_nonneg fun v _ => mul_nonneg (Place.weight_pos _).le ((hu p v).2.2.2 hp).2
  have hh := hs.summable.sum_le_tsum S hpos
  rw [hs.tsum_eq] at hh
  refine ⟨U,fun p v => ⟨(hu p v).1,(hu p v).2.1⟩,he,h0,le_trans (le_of_eq ?_) hh⟩
  exact sum_congr rfl fun p h => by rw [netAt,he p h]

theorem box_stable [IsGalois ℚ E] (hn : Nonrational x y) (ho : Off S x y)
    (ht : BoxFamily S x y T) (hf : Target x y S < gain S T) :
    Interior S T ∧ ∃ U : Family E, Wdata x y U ∧ Stable x y U ∧
      (∀ p ∈ S, U p = T p) ∧ (∀ p ∉ S, ∀ v, (U p v).w=0) ∧ ¬estimate x y U := by
  obtain ⟨U,hu,he,h0,hg⟩ := full_extension hn ho ht
  have hw : Wdata x y U := ⟨fun p v => (hu p v).1,S,h0⟩
  have hfail : ¬estimate x y U := by
    rw [estimate_score,not_le,height_eq S ho]
    unfold Target at hf
    linarith only [hf,hg]
  obtain ⟨hs,hi⟩ := failure_inside hn hu hfail
  refine ⟨?_,U,hw,hs,he,h0,hfail⟩
  intro a ha
  let f := shortRepresentative a ha
  obtain ⟨hx,hp⟩ := hi f
  have he1 : excessMass f U = ∑ p ∈ S, excessAt f T p := by
    rw [excessMass,tsum_eq_sum (s:=S) (fun p h => by simp [excessAt,signedWeight,h0 p h])]
    exact sum_congr rfl (fun p h => by simp [excessAt,he p h])
  have he2 : totalCost U = ∑ p ∈ S, sourceCost T p := by
    rw [totalCost,tsum_eq_sum (s:=S) (fun p h => by simp [sourceCost,h0 p h])]
    exact sum_congr rfl (fun p h => by simp [sourceCost,he p h])
  rw [paid,not_le,he1,he2] at hp
  rw [he1] at hx
  exact ⟨hx,hp⟩

end
end Global366

#print axioms Global366.relaxed_three
#print axioms Global366.box_control_delta
#print axioms Global366.box_control
#print axioms Global366.box_stable
