import Gaussian
import Concentration

/-! Fixed-profile versions of the scalar comparison with upper
reflection sign, the direct determinant bound and the passage from
zero-weight alternate readings to increasing order. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {x y : E} {T : Family E}

theorem scalar_reserve :
    Profile366.contact - mass*Bsource + 89/100 ≤ Asource := by
  have h := charge_upper
  rw [mass]
  linarith only [B_lower,h]

theorem determinant_direct (h : Nonrational x y) (ht : Wdata x y T) (a : Flag) :
    (∑' p, sourceGain T p) + 89/200 ≤
      mass * (∑' p, detAt a x y p) + Asource/2 - (excessMass a T-mass)*Bsource/2 := by
  linarith only [column_sum a h ht (gain_summable h ht).hasSum,scalar_reserve]

theorem heavy_slack (h : Nonrational x y) (ht : Wdata x y T) (a : Flag)
    (heavy : mass ≤ excessMass a T) :
    score T + 89/200 ≤ mass * projective x y + Asource/2 := by
  have hd := mul_le_mul_of_nonneg_left (detHeight a h).2 (show 0 ≤ mass by norm_num [mass])
  have hc := (mul_le_mul_of_nonneg_right heavy (height_flag_pos a).le).trans (cost_covers a ht)
  have he := mul_nonneg (sub_nonneg.mpr heavy) Bsource_pos.le
  unfold score
  linarith only [determinant_direct h ht a,hd,hc,he]

theorem fitted_direct {t : Test p} {X Y : ℂ_[p]} (hf : Fits t X Y) :
    D t = direct (prism p) t.s t.w := by
  unfold D
  split
  · next hm =>
      obtain ⟨hw,hp⟩ := hf.2.2 hm
      rw [hw]
      exact back_eq_direct _ _ hf.1.choose_spec.2.1 hp
  · rfl

/-- All local maximizers can be taken in increasing slot order. -/
theorem forward_best (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val) :
    ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧ permitted t ∧
      t.middle = false ∧ net t = localTop x y p v := by
  obtain ⟨t,hf,hp,he,-⟩ := top_attained h p v
  refine ⟨chooseWeight t t.w,⟨hf.1,hf.2.1,by simp [chooseWeight]⟩,hp,rfl,?_⟩
  rw [← he,net,net,fitted_direct hf]
  rfl

def Maximizing (x y : E) (T : Family E) : Prop :=
  allowed x y T ∧ ∀ p v, (T p v).middle = false ∧ net (T p v) = localTop x y p v

theorem maximizing_exists (h : Nonrational x y) : ∃ T : Family E, Maximizing x y T := by
  choose t ht using (fun p v => forward_best h p v)
  exact ⟨t,fun p v => ⟨(ht p v).1,(ht p v).2.1⟩,fun p v => (ht p v).2.2⟩

theorem maximizing_score (h : Nonrational x y) (hm : Maximizing x y T) :
    peak x y = score T + Profile366.contact/2 := by
  obtain ⟨S,hS⟩ := markSupport_exists x y h
  have he : peakAt x y = netAt T := by
    funext p
    apply sum_congr rfl
    intro v _
    rw [(hm.2 p v).2]
  rw [peak,he,(score_sum h (allowed_data hS hm.1)).tsum_eq]

theorem maximizing_iff (h : Nonrational x y) (hm : Maximizing x y T) :
    markBound x y ↔ estimate x y T := by
  rw [markBound,maximizing_score h hm,estimate_score]
  constructor <;> intro he <;> linarith only [he]

end
end Global366
#print axioms Global366.scalar_reserve
#print axioms Global366.determinant_direct
#print axioms Global366.heavy_slack
#print axioms Global366.fitted_direct
#print axioms Global366.maximizing_exists
#print axioms Global366.maximizing_iff
