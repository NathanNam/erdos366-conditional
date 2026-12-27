import Concentration
import ShiftCeiling
import UnitCeiling
import WeightBox

/-! A weight on a line of large height is unnecessary. At all other
lines restrict the weight to a bounded interval. Above 3, a positive
payment is useful only where the slope has positive valuation. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}


def permitted (t : Test p) : Prop :=
  t.w = 0 ∨ (flagHeight t.f < Bsource/2 ∧ ∃ c : ℝ, VExact p.val t.s c ∧
    (if 5 ≤ p.val then t.w ≤ c else t.w ≤ weightBox (prism p) t.s c))

theorem paid_line_mem {t : Test p} (h : permitted t) (hn : t.w ≠ 0) :
    (t.f.i,t.f.j) ∈ shortLines ∨ (-t.f.i,-t.f.j) ∈ shortLines :=
  shortFlag_mem _ (h.resolve_left hn).1

theorem unit_permitted {t : Test p} (h : permitted t) (hp : 5 ≤ p.val)
    (hw : 0 ≤ t.w) (h0 : flagHeight t.f < Bsource/2 → VExact p.val t.s 0) :
    t.w = 0 := by
  rcases h with h|⟨hs,c,hc,h⟩
  · exact h
  rw [ite_eq_left hp,hc.unique (h0 hs)] at h
  exact le_antisymm h hw

def chooseWeight (t : Test p) (w : ℝ) : Test p := {t with w:=w,middle:=false}

private theorem better {t : Test p} {w : ℝ} (hd : t.middle ≠ true)
    (h : direct (prism p) t.s t.w - t.w*flagHeight t.f ≤
      direct (prism p) t.s w - w*flagHeight t.f) :
    net t ≤ net (chooseWeight t w) := by
  simp only [net,D,ite_eq_right hd,chooseWeight,Bool.false_eq_true,ite_false]
  exact mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)

theorem improve {x y : E} {t : Test p} {v : PPlace E p.val}
    (h : Nonrational x y) (hf : Fits t (atPlace p v x) (atPlace p v y)) :
    ∃ u : Test p, Fits u (atPlace p v x) (atPlace p v y) ∧ permitted u ∧ net t ≤ net u ∧
      (t.w=0 → u.w=0) := by
  by_cases hw : t.w=0
  · exact ⟨t,hf,Or.inl hw,le_rfl,id⟩
  have hd : t.middle ≠ true := fun he => hw (hf.2.2 he).1
  have hw' := hf.2.1
  have fit (w : ℝ) (hh : 0 ≤ w) :
      Fits (chooseWeight t w) (atPlace p v x) (atPlace p v y) :=
    ⟨hf.1,hh,by simp [chooseWeight]⟩
  have red (w : ℝ) (hle : w ≤ t.w) (hd' : direct (prism p) t.s t.w ≤ direct (prism p) t.s w) :
      net t ≤ net (chooseWeight t w) :=
    better hd (sub_le_sub hd' (mul_le_mul_of_nonneg_right hle (height_flag_pos _).le))
  by_cases hs : flagHeight t.f < Bsource/2
  · obtain ⟨c,hc,_⟩ := contact_depth (a:=t.f) h hf (by rw [sameLine,mul_comm])
    have hc0 := hc.bound_iff.mp hf.1.choose_spec.2.1
    by_cases hp : 5 ≤ p.val
    · rcases le_total t.w c with small|big
      · exact ⟨t,hf,Or.inr ⟨hs,c,hc,by rw [ite_eq_left hp]; exact small⟩,le_rfl,id⟩
      · exact ⟨_,fit c hc0,Or.inr ⟨hs,c,hc,by simp [chooseWeight,hp]⟩,
          red c big (depthSlope _ hp hc0 hc big),fun h0 => False.elim (hw h0)⟩
    · rcases le_total t.w (weightBox (prism p) t.s c) with small|big
      · exact ⟨t,hf,Or.inr ⟨hs,c,hc,by rw [ite_eq_right hp]; exact small⟩,le_rfl,id⟩
      · exact ⟨_,fit 0 le_rfl,Or.inl rfl,red 0 hw' (largeWeight _ hc hc0 hw' big),fun _ => rfl⟩
  · refine ⟨_,fit 0 le_rfl,Or.inl rfl,better hd ?_,fun _ => rfl⟩
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hs) hw'
    have hi := directSlope (prism p) hf.1.choose_spec.2.1 hw'
    linarith only [hm,hi]

variable {x y : E} {T U : Family E}

def score (T : Family E) := (∑' p, sourceGain T p) - totalCost T

theorem score_sum (h : Nonrational x y) (ht : Wdata x y T) :
    HasSum (netAt T) (score T + Profile366.contact/2) := by
  simpa only [net_eq,score] using
    (((gain_summable h ht).hasSum.sub (cost_sum ht)).add (allContact.div_const 2))

theorem estimate_score : estimate x y T ↔ score T ≤ mass * projective x y + Asource/2 :=
  (sub_le_iff_le_add).symm

theorem score_mono (h : Nonrational x y) (ht : Wdata x y T) (hu : Wdata x y U)
    (hbetter : ∀ p v, net (T p v) ≤ net (U p v)) : score T ≤ score U := by
  have hle : ∀ p, netAt T p ≤ netAt U p := fun p =>
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hbetter p v) (Place.weight_pos v.place).le
  have := hasSum_le hle (score_sum h ht) (score_sum h hu)
  linarith

theorem restrict_weights (h : Nonrational x y) (ht : Wdata x y T) :
    ∃ U : Family E, Wdata x y U ∧ (∀ p v, permitted (U p v)) ∧ score T ≤ score U := by
  choose U hU using (fun p v => improve h (ht.1 p v))
  obtain ⟨S,hS⟩ := ht.2
  have hu : Wdata x y U :=
    ⟨fun p v => (hU p v).1,S,fun p hp v => (hU p v).2.2.2 (hS p hp v)⟩
  exact ⟨U,hu,fun p v => (hU p v).2.1,score_mono h ht hu (fun p v => (hU p v).2.2.1)⟩

end
end Global366
#print axioms Global366.improve
#print axioms Global366.score_sum
#print axioms Global366.restrict_weights
