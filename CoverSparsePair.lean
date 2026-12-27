import CoverSparse

/-! The two-line estimate keeps both short determinants in the
archimedean norm. Distinct lines of form one contribute a pair of
different summands among x, y and x+y. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {E : Type} [Field E] [NumberField E]
variable {x y : E} {S : Finset Nat.Primes} {T : Family E} {L : Finset Flag} {f g : Flag}

namespace HexContacts

private theorem line_follow {k : Flag} (hf : sameLine f g) (hg : sameLine g k) :
    sameLine f k := by
  unfold sameLine at hg ⊢
  rcases same_sign hf with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [hi,hj,hg]

private theorem same_norm (hf : sameLine f g) (u v : ℂ) :
    ‖(f.i:ℂ)*v - f.j*u‖^2 = ‖(g.i:ℂ)*v - g.j*u‖^2 := by
  rcases same_sign hf with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [hi,hj]
  · rw [show (f.i:ℂ)*v - f.j*u = -((g.i:ℂ)*v - g.j*u) by rw [hi,hj]; push_cast; ring,norm_neg]

private theorem pair_metric (hf : f.form = 1) (hg : g.form = 1)
    (hne : ¬sameLine f g) (u v : ℂ) :
    ‖(f.i:ℂ)*v - f.j*u‖^2 + ‖(g.i:ℂ)*v - g.j*u‖^2 ≤ ‖u‖^2 + ‖v‖^2 + ‖u+v‖^2 := by
  have imp {k : Flag} (h₁ : sameLine k f) (h₂ : sameLine k g) : False :=
    hne (line_follow (by unfold sameLine at h₁ ⊢; rw [mul_comm,mul_comm f.j,← h₁]) h₂)
  rcases form_one hf with h₁|h₁|h₁ <;> rcases form_one hg with h₂|h₂|h₂
    <;> first | exact (imp h₁ h₂).elim |
      (rw [← same_norm h₁,← same_norm h₂]; simp [X,Y,Z,add_comm v u] <;>
        linarith only [sq_nonneg ‖u‖,sq_nonneg ‖v‖,sq_nonneg ‖u+v‖])

private theorem radial_pair {a b d : ℝ} (ha : 0<a) (hb : 0<b) (hd : a^2+b^2 ≤ d) :
    Real.log a + Real.log b + Real.log 2 - Real.log 3/2 ≤
      2 * Real.log (Real.sqrt (d / Real.sqrt 3)) := by
  have hle : a*b*2 ≤ d := by nlinarith [sq_nonneg (a-b)]
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hle
  have h := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul ha.ne' hb.ne'] at h
  rw [Real.log_sqrt (by positivity),Real.log_div hp.ne' (by positivity),Real.log_sqrt (by norm_num)]
  linarith only [h]

private def archDet (x y : E) (f : Flag) (τ : E →ₐ[ℚ] ℂ) :=
  Real.log ‖τ ((f.i:E)*y-f.j*x)‖

private theorem contact_ledger (hn : Nonrational x y) (S : Finset Nat.Primes) (f : Flag) :
    contactSum S f x y ≤ (∑' p, heightAt x y p) +
      (∑ τ : E →ₐ[ℚ] ℂ, archDet x y f τ) / (Module.finrank ℚ E : ℝ) := by
  have hf := (summable_heightAt hn).hasSum.sub (hasSum_finite_log ((f.i:E)*y-f.j*x))
  have he : detAt f x y = (fun p : Nat.Primes => heightAt x y p -
      ∑ v : PPlace E p.val, v.place.weight * Real.log (v.val.abv ((f.i:E)*y-f.j*x))) := by
    funext p
    simp only [detAt,heightAt,mul_sub,sum_sub_distrib]
  rw [← he,sub_neg_eq_add] at hf
  exact ((detHeight f hn).1.sum_le_tsum S fun p _ => detAt_nonneg hn f p).trans_eq hf.tsum_eq

theorem contact_pair (hn : Nonrational x y) (S : Finset Nat.Primes)
    (hf : f.form = 1) (hg : g.form = 1) (hne : ¬sameLine f g) :
    contactSum S f x y + contactSum S g x y + (Real.log 2 - Real.log 3/2) ≤
    2 * projective x y := by
  have h (τ : E →ₐ[ℚ] ℂ) :
      archDet x y f τ + archDet x y g τ + (Real.log 2 - Real.log 3/2) ≤
      2 * Real.log (Real.sqrt ((‖τ x‖^2+‖τ y‖^2+‖τ x+τ y‖^2)/Real.sqrt 3)) := by
    rw [← add_sub_assoc]
    exact radial_pair (norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (det_ne f hn)))
      (norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr (det_ne g hn)))
      (by simpa only [map_sub,map_mul,map_intCast] using pair_metric hf hg hne (τ x) (τ y))
  have hpos : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have H := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun τ _ => h τ)) hpos.le
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,AlgHom.card,nsmul_eq_mul,add_div,add_div,
    mul_div_cancel_left₀ _ hpos.ne',← mul_sum,mul_div_assoc] at H
  unfold projective archMean
  linarith only [H,contact_ledger hn S f,contact_ledger hn S g]

theorem pair_paid (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hc : Covers S T {f,g}) (hf : f.form=1) (hg : g.form=1) (hne : f ≠ g)
    (hh : 2.534 ≤ height S x y) : gain S T ≤ Target x y S := by
  by_cases h : sameLine f g
  · have h' : Covers S T {f} := by
      intro p hp v hv
      obtain ⟨k,hk,he⟩ := hc p hp v hv
      simp only [mem_insert,mem_singleton] at hk
      refine ⟨f,mem_singleton_self _,?_⟩
      rcases hk with rfl|rfl
      · exact he
      · exact line_follow h he
    exact sparse_one hn ho ht ⟨_,h',by simp⟩ (by linarith only [hh])
  apply contact_paid hn ht hc
  rw [← height_eq S ho,mass,sum_insert (by simpa using hne : f ∉ ({g} : Finset Flag)),
    sum_singleton,rate,rate,ite_eq_left hf,ite_eq_left hg]
  rw [← height_eq S ho] at hh
  linarith only [contact_pair hn S hf hg h,hh,charge_upper,Real.log_two_gt_d9,Spectral93.log_three.2]

end HexContacts

theorem sparse_two_joint (hn : Nonrational x y) (ho : Off S x y) (ht : admissible S x y T)
    (hs : ∃ L : Finset Flag, Covers S T L ∧ L.card ≤ 2) (hh : 2.534 ≤ height S x y) :
    gain S T ≤ Target x y S := by
  obtain ⟨L,hc,hl⟩ := hs
  let M := L.filter fun f => flagHeight f < Bsource/2
  have hM : Covers S T M := covers_short ht hc
  have hshort (f) (hf : f ∈ M) := (mem_filter.mp hf).2
  have hcard : M.card ≤ 2 := (card_filter_le ..).trans hl
  rcases lt_or_eq_of_le hcard with hm|hm
  · exact sparse_one hn ho ht ⟨M,hM,by omega⟩ (by linarith only [hh])
  by_cases he : ∀ f ∈ M, f.form = 1
  · obtain ⟨f,g,hfg,hM'⟩ := card_eq_two.mp hm
    rw [hM'] at hM he
    exact HexContacts.pair_paid hn ho ht hM (he f (by simp)) (he g (by simp)) hfg hh
  push Not at he
  obtain ⟨f,hf,hne⟩ := he
  apply contact_paid hn ht hM
  rw [← height_eq S ho,mass,← add_sum_erase _ _ hf]
  rw [← height_eq S ho] at hh
  have hcard' : (M.erase f).card ≤ 1 := by rw [card_erase_of_mem hf,hm]
  have h := contact_small_sum hn S (fun g hg => hshort g (mem_of_mem_erase hg))
    (by linarith only [hh]) hcard'
  rw [Nat.cast_one] at h
  linarith only [h,contact_other hn S f (hshort f hf) hne,charge_upper,hh]

end
end Global366
#print axioms Global366.HexContacts.contact_pair
#print axioms Global366.sparse_two_joint
