import Tangent

/-! Only lines making a positive contribution above scalar overlap
are charged. A line is charged at most once however often it is used. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

variable {x y : E} {S : Finset Nat.Primes} {T : Family E} {L : Finset Flag}

theorem zero_ceiling {t : Test p} {X Y : ℂ_[p]} (ht : Fits t X Y)
    (hz : t.w=0 ∨ Bsource/2 ≤ flagHeight t.f) :
    net t ≤ Cprime p := by
  have h := column_log (c:=0) (a:=1) ht (.inl ⟨rfl,rfl⟩)
  unfold net
  rcases hz with h0|h0
  · rw [h0] at h ⊢
    linarith only [h]
  · linarith only [h,mul_le_mul_of_nonneg_left h0
      (mul_nonneg ht.2.1 (Real.log_natCast_nonneg p.val))]

theorem local_mixed {v : PPlace E p.val} {t : Test p}
    (h : Nonrational x y) (ht : Fits t (atPlace p v x) (atPlace p v y))
    (f : Flag) (hf : sameLine f t.f) :
    net t ≤ Cprime p + rate f * contactAt f p v x y := by
  by_cases hu : flagHeight t.f < Bsource/2
  · obtain ⟨c,hc,he⟩ := contact_depth h ht hf
    have hi := mixed_direct (prism p) ht.1.choose_spec.2.1 ht.2.1 hc
    have hm := mixed_rate f (by rwa [same_height hf]) ht.2.1 c
    have hv := mul_le_mul_of_nonneg_right (add_le_add hi hm) (Real.log_natCast_nonneg p.val)
    rw [net,fitted_direct ht,← same_height hf,he,Cprime_pair]
    unfold overlapUnits at hv
    linarith only [hv]
  · exact (zero_ceiling ht (Or.inr (le_of_not_gt hu))).trans
      (le_add_of_nonneg_right (mul_nonneg (rate_pos f).le (contact_nonneg f h p v)))

def Covers (S : Finset Nat.Primes) (T : Family E) (L : Finset Flag) :=
  ∀ p ∈ S, ∀ v, Cprime p < net (T p v) → ∃ f ∈ L, sameLine f (T p v).f

theorem prime_mixed (h : Nonrational x y) (ht : admissible S x y T)
    (hc : Covers S T L) (hp : p ∈ S) :
    netAt T p ≤ Cprime p + ∑ f ∈ L, rate f * detAt f x y p := by
  have hv (v : PPlace E p.val) :
      net (T p v) ≤ Cprime p + ∑ f ∈ L, rate f * contactAt f p v x y := by
    have hn (f : Flag) (_ : f ∈ L) : 0 ≤ rate f * contactAt f p v x y :=
      mul_nonneg (rate_pos f).le (contact_nonneg f h p v)
    rcases le_or_gt (net (T p v)) (Cprime p) with le|gt
    · exact le.trans (le_add_of_nonneg_right (sum_nonneg hn))
    obtain ⟨f,hf,he⟩ := hc p hp v gt
    exact (local_mixed h (ht p hp v) f he).trans
      (add_le_add le_rfl (single_le_sum hn hf))
  have hg := sum_le_sum (s:=univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (hv v) (Place.weight_pos v.place).le)
  simp only [mul_add,sum_add_distrib,← sum_mul,sum_weights,one_mul] at hg
  refine hg.trans (le_of_eq (congrArg (Cprime p + ·) ?_))
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [detAt,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem cprime_nonneg (p : Nat.Primes) : 0 ≤ Cprime p := by
  rw [Cprime_pair]
  apply mul_nonneg (Real.log_natCast_nonneg _)
  change 0 ≤ overlapUnits p
  by_cases h : p.val = 2
  · rw [overlap2 h]; norm_num
  by_cases h3 : p.val = 3
  · rw [overlap3 h3]; norm_num
  have h4 : p.val ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ p.prop)
  have := p.prop.two_le
  rw [overlap5 (by omega : 5 ≤ p.val)]

theorem detAt_nonneg (h : Nonrational x y) (f : Flag) (p : Nat.Primes) :
    0 ≤ detAt f x y p :=
  sum_nonneg fun v _ => mul_nonneg (Place.weight_pos v.place).le (contact_nonneg f h p v)

def contactSum (S : Finset Nat.Primes) (f : Flag) (x y : E) := ∑ p ∈ S, detAt f x y p

theorem contact_le (h : Nonrational x y) (S : Finset Nat.Primes) (f : Flag) :
    contactSum S f x y ≤ flagHeight f + projective x y :=
  ((detHeight f h).1.sum_le_tsum S fun p _ => detAt_nonneg h f p).trans (detHeight f h).2

theorem sum_mixed (h : Nonrational x y) (ht : admissible S x y T) (hc : Covers S T L) :
    gain S T ≤ Profile366.contact + ∑ f ∈ L, rate f * contactSum S f x y := by
  have he := sum_le_sum (s:=S) (fun _ hp => prime_mixed h ht hc hp)
  rw [sum_add_distrib,sum_comm (s:=S) (t:=L)] at he
  have h0 := allContact.summable.sum_le_tsum S (fun p _ => cprime_nonneg p)
  rw [allContact.tsum_eq] at h0
  exact he.trans (add_le_add h0 (le_of_eq (sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm))))

def Target (x y : E) (S : Finset Nat.Primes) :=
  mass * height S x y + (Asource + Profile366.contact)/2

theorem contact_paid (h : Nonrational x y) (ht : admissible S x y T) (hc : Covers S T L)
    (he : (∑ f ∈ L, rate f * contactSum S f x y) + (Profile366.contact-Asource)/2 ≤
      mass * height S x y) : gain S T ≤ Target x y S := by
  unfold Target
  linarith only [sum_mixed h ht hc,he]

end
end Global366

#print axioms Global366.local_mixed
#print axioms Global366.sum_mixed
#print axioms Global366.contact_paid
