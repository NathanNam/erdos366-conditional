import Sparse
import FiniteMark

/-! An explicit global bound on all the weights in a strict failure.
Each of the twelve lines is charged once, even over a large field. -/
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

def shortList : Finset Flag :=
  shortLines.attach.image (fun u => shortRepresentative u.val u.prop)

theorem shortList_card : shortList.card ≤ 12 :=
  card_image_le.trans (by rw [card_attach,shortLines_card])

theorem shortList_low (a : Flag) (ha : a ∈ shortList) : flagHeight a < Bsource/2 := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  exact (shortLines_realized u.val u.prop).choose_spec.2

theorem shortList_mem (a : Flag) (h : flagHeight a < Bsource/2) :
    ∃ f ∈ shortList, sameLine f a := by
  obtain ⟨u,hu,ho⟩ : ∃ u ∈ shortLines, onLine a u := by
    rcases shortFlag_mem a h with h'|h'
    · exact ⟨_,h',Or.inl rfl⟩
    · exact ⟨_,h',Or.inr rfl⟩
  refine ⟨shortRepresentative u hu, mem_image.mpr ⟨⟨u,hu⟩,mem_attach ..,rfl⟩,?_⟩
  exact onLine_same (Or.inl (shortLines_realized u hu).choose_spec.1) ho

def charge (t : Test p) := t.w * Real.log p.val
def spent (S : Finset Nat.Primes) (T : Family E) :=
  ∑ q ∈ S, ∑ v : PPlace E q.val, v.place.weight * charge (T q v)

theorem local_spent {v : PPlace E p.val} {t : Test p}
    (h : Nonrational x y) (ht : Fits t (atPlace p v x) (atPlace p v y))
    (hp : permitted t) :
    net t + charge t ≤ Cprime p + ∑ f ∈ shortList, mass * contactAt f p v x y := by
  have nn (f : Flag) (_ : f ∈ shortList) : 0 ≤ mass * contactAt f p v x y :=
    mul_nonneg (by norm_num [mass]) (contact_nonneg f h p v)
  rcases hp with hw|⟨hs,_⟩
  · rw [charge,hw,zero_mul,add_zero]
    exact (zero_ceiling ht (Or.inl hw)).trans (le_add_of_nonneg_right (sum_nonneg nn))
  obtain ⟨f,hf,he⟩ := shortList_mem t.f hs
  refine le_trans ?_ (add_le_add le_rfl (single_le_sum nn hf))
  obtain ⟨c,hc,hv⟩ := contact_depth h ht he
  have m := column_log (a:=-1) ht (Or.inr ⟨hc,rfl⟩)
  have hl := mul_nonneg ht.2.1 (Real.log_natCast_nonneg p.val)
  rw [net,charge,hv]
  linarith only [m,mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ Bsource by linarith [B_lower]) hl,
    mul_nonneg hl (height_flag_pos t.f).le]

theorem spent_le (h : Nonrational x y) (ht : admissible S x y T)
    (hp : ∀ p ∈ S, ∀ v, permitted (T p v)) :
    gain S T + spent S T ≤ Profile366.contact +
      ∑ f ∈ shortList, mass * contactSum S f x y := by
  have he (q : Nat.Primes) (hq : q ∈ S) :
      netAt T q + ∑ v : PPlace E q.val, v.place.weight * charge (T q v) ≤
        Cprime q + ∑ f ∈ shortList, mass * detAt f x y q := by
    have hg := sum_le_sum (s:=univ) (fun v _ => mul_le_mul_of_nonneg_left
      (local_spent h (ht q hq v) (hp q hq v)) (Place.weight_pos v.place).le)
    simp only [mul_add,sum_add_distrib,← sum_mul,sum_weights,one_mul] at hg
    refine hg.trans (le_of_eq (congrArg (Cprime q + ·) ?_))
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    rw [detAt,mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm ..)
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_comm (s:=S) (t:=shortList)] at hh
  have h0 := allContact.summable.sum_le_tsum S (fun q _ => cprime_nonneg q)
  rw [allContact.tsum_eq] at h0
  exact hh.trans (add_le_add h0 (le_of_eq (sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm))))

theorem spent_bound (h : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hp : ∀ p ∈ S, ∀ v, permitted (T p v)) (hh : projective x y ≤ 15)
    (hf : Target x y S < gain S T) : spent S T < 239 := by
  have hu := spent_le h ht hp
  have hc (f : Flag) (hmem : f ∈ shortList) :
      mass * contactSum S f x y ≤ mass*(1.05+projective x y) :=
    mul_le_mul_of_nonneg_left ((contact_le h S f).trans
      (add_le_add (short_height _ (shortList_low f hmem)) le_rfl)) (by norm_num [mass])
  have hm := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul] at hm
  have h12 : (shortList.card:ℝ) ≤ 12 := by exact_mod_cast shortList_card
  have hp0 : 0 ≤ projective x y := (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)).trans
    (height_min h)
  have hv := mul_le_mul_of_nonneg_right h12
    (show 0 ≤ mass*(1.05+projective x y) by unfold mass; positivity)
  rw [Target,← height_eq S ho] at hf
  unfold mass at hu hm hv hf
  linarith only [hu,hm,hv,hf,hh,charge_upper]

theorem weight_bound (ht : admissible S x y T) (hd : Module.finrank ℚ E ≤ 10368)
    (hs : spent S T < 239) (hq : p ∈ S) (v : PPlace E p.val) :
    (T p v).w < 2^22 := by
  have nn (q : Nat.Primes) (hq' : q ∈ S) (u : PPlace E q.val) (_ : u ∈ (univ : Finset _)) :
      0 ≤ u.place.weight * charge (T q u) :=
    mul_nonneg (Place.weight_pos u.place).le
      (mul_nonneg (ht q hq' u).2.1 (Real.log_natCast_nonneg q.val))
  have hv := (single_le_sum (nn p hq) (mem_univ v)).trans
    (single_le_sum (fun q he => sum_nonneg (nn q he)) hq)
  have hd' : (Module.finrank ℚ E : ℝ) ≤ 10368 := by exact_mod_cast hd
  have h0 : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hw : 1/10368 ≤ v.place.weight := by
    rw [one_div]
    exact (one_div_le_one_div_of_le h0 hd' |>.trans (by simpa using Place.inv_finrank_le_weight v.place)) |>.trans' (by rw [one_div])
  have hl : 0.69 ≤ Real.log p.val := by
    have hg := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ p.val by exact_mod_cast p.prop.two_le)
    linarith only [hg,Real.log_two_gt_d9]
  by_contra! he
  have hc := mul_le_mul hw (mul_le_mul he hl (by norm_num) (ht p hq v).2.1)
    (by norm_num) (Place.weight_pos v.place).le
  exact (by norm_num : ¬ (1:ℝ)/10368*(2^22*0.69)<239) (hc.trans_lt (hv.trans_lt hs))

end
end Global366

#print axioms Global366.spent_bound
#print axioms Global366.weight_bound
