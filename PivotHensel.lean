import Lift93

namespace Global366.SlotLift
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt Polynomial Lift93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ)

open OAI.NumberTheory.Transcendence.Arith.Local

theorem nat_unit (n : ℕ) (hn : 0 < n) : IsUnit (n : B F) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : p.val ∣ n
    · have hu : IsUnit (p.val : B F) := by
        simpa using IsLocalization.Away.algebraMap_isUnit (S := B F) (p.val : F.A)
      have hv := ih (n / p.val) (Nat.div_lt_self hn p.prop.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hn hp) p.prop.pos)
      simpa only [← Nat.cast_mul,Nat.mul_div_cancel' hp] using hu.mul hv
    · have hu : IsUnit (n : F.A) := by
        apply F.unit
        refine le_antisymm (F.norm_le _) (le_of_not_gt ?_)
        rw [map_natCast,← map_natCast (algebraMap ℚ_[p] ℂ_[p]),norm_algebraMap',
          Padic.norm_natCast_lt_one_iff]
        exact hp
      simpa using hu.map (incl F)

theorem int_unit (z : ℤ) (hz : z ≠ 0) : IsUnit (z : B F) := by
  have h := nat_unit F z.natAbs (Int.natAbs_pos.mpr hz)
  rw [Nat.cast_natAbs] at h
  rcases le_total 0 z with h1 | h1
  · rwa [abs_of_nonneg h1] at h
  · rw [abs_of_nonpos h1,Int.cast_neg] at h
    simpa using h.neg

def rational : ℚ →+* B F :=
  IsLocalization.lift (S := ℚ) (M := nonZeroDivisors ℤ) (g := Int.castRingHom (B F))
    (fun z => int_unit F z.val (mem_nonZeroDivisors_iff_ne_zero.mp z.property))

scoped instance ratB : Algebra ℚ (B F) := (rational F).toAlgebra

private theorem loc_eval {s : ℂ_[p]} {x : B F} (hx : loc F j x = inl s) (Q : ℚ[X]) :
    loc F j (aeval x Q) = inl (aeval s Q) := by
  rw [← RingHom.toRatAlgHom_apply (loc F j),← aeval_algHom_apply,
    RingHom.toRatAlgHom_apply,hx]
  exact aeval_algHom_apply (inlAlgHom ℚ ℂ_[p] ℂ_[p]) s Q

private theorem correct {Q : ℚ[X]} (hq : Q.Separable) {s : ℂ_[p]} (hs : aeval s Q = 0)
    {x : B F} (hx : loc F j x = inl s) {k : ℕ} (hk : 2 ≤ k)
    (hd : incl F (F.ξ j)^k ∣ aeval x Q) :
    ∃ y : B F, loc F j y = inl s ∧ incl F (F.ξ j)^(k+1) ∣ aeval y Q := by
  let t := incl F (F.ξ j)
  have hu : IsUnit (loc F j (aeval x Q.derivative)) := by
    rw [loc_eval F j hx]
    exact isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (hq.aeval_derivative_ne_zero hs))
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  obtain ⟨z,hz⟩ := loc_surj F j u
  have he : t ∣ 1 - aeval x Q.derivative*z := by
    apply dvd_trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
    rw [←loc_zero,map_sub,map_one,map_mul,hz,hu,sub_self]
  let y := -(aeval x Q*z)
  have hy : t^k ∣ y := dvd_neg.mpr (dvd_mul_of_dvd_left hd _)
  have hy0 : loc F j y = 0 := (loc_zero F j _).mpr ((pow_dvd_pow t hk).trans hy)
  refine ⟨x+y,by rw [map_add,hx,hy0,add_zero],?_⟩
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (Q.map (algebraMap ℚ (B F))) x y
  simp only [derivative_map,eval_map_algebraMap] at hc
  rw [←hc,add_assoc,show aeval x Q.derivative*y+aeval x Q =
    aeval x Q*(1-aeval x Q.derivative*z) by unfold y; ring]
  apply dvd_add
  · apply dvd_mul_of_dvd_right
    rw [sq]
    exact (pow_dvd_pow t (show k+1 ≤ k+k by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul hy hy)
  · rw [pow_succ]
    exact mul_dvd_mul hd he

theorem hensel {Q : ℚ[X]} (hq : Q.Separable) {s : ℂ_[p]} (hs : aeval s Q = 0) (d : ℕ) :
    ∃ x : B F, loc F j x = inl s ∧ incl F (F.ξ j)^d ∣ aeval x Q := by
  suffices ∃ x : B F, loc F j x = inl s ∧ incl F (F.ξ j)^(d+2) ∣ aeval x Q by
    obtain ⟨x,hx,h⟩ := this
    exact ⟨x,hx,(pow_dvd_pow _ (by omega : d ≤ d+2)).trans h⟩
  induction d with
  | zero =>
    obtain ⟨x,hx⟩ := loc_surj F j (inl s)
    exact ⟨x,hx,(loc_zero F j _).mp (by rw [loc_eval F j hx,hs,inl_zero])⟩
  | succ d ih =>
    obtain ⟨x,hx,h⟩ := ih
    exact correct F j hq hs hx (by omega : 2 ≤ d+2) h

end
end Global366.SlotLift
#print axioms Global366.SlotLift.nat_unit
#print axioms Global366.SlotLift.int_unit
#print axioms Global366.SlotLift.rational
#print axioms Global366.SlotLift.ratB
#print axioms Global366.SlotLift.hensel
