import OcticFrame
import OcticArch

/- The height contribution is paid using a rational exponent selected for each
   pair. No fixed exponent or assumption on irreducibility is needed. -/
namespace OcticGlobal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real QuarticArch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem bound (g : Global Shape.Local) {X : Qbar} {w v : Fin 4 → Qbar}
    (h : Factored X w) (h' : Factored (-X) v) {B : ℤ} (hx : X^2=(B:Qbar))
    (big : 2^182 ≤ B.natAbs) {q cost : ℝ} (hq : 1 < q) {G : Nat.Primes → ℝ}
    (price : HasPrimeSum G cost) (localScores : Scores w v q G) :
    cost ≤ log B.natAbs / 12 + log 8 / 6 + 0.0001 + log 3 / 2 + max 0 (log 24 + budget q) := by
  classical
  have blo : (2:ℝ)^182 ≤ B.natAbs := by exact_mod_cast big
  have bp : 0 < (B.natAbs:ℝ) := by linarith only [blo]
  have high : 2^94 ≤ 8*√(B.natAbs:ℝ) := by
    have lo : 2^91 ≤ √(B.natAbs:ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul]
      exact blo
    linarith only [lo]
  obtain ⟨α,sel⟩ := choose high
  obtain ⟨large,payment⟩ := paid high sel
  obtain ⟨ω,hω⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R,card,stable,avoid,mem⟩ := envelope h h' hx (by omega) ω
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq
    (pair w v i ^ α.num.natAbs) α.den_pos
  have arg (i) : a i / (a i / pair w v i) = pair w v i := by
    have nz : a i ≠ 0 := by
      intro hn
      have t := ha i
      rw [hn,zero_pow α.den_pos.ne'] at t
      exact (pow_ne_zero _ (pair_nz h h' i)) t.symm
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ nz]
  have hs := price.sub (HasPrimeSum.three.const_mul ((1-(α:ℝ))/2))
  have cmp : primeSum (fun p => G p - (1-(α:ℝ))/2 * (if p.val=3 then 1 else 0)) ≤
      top (8*√(B.natAbs:ℝ)) α + Shape.hex.delta +
        max 0 (log ((Shape.hex.n:ℝ)*R.card/2) + budget q) := by
    refine g .hex ω R a (fun i => a i / pair w v i) q _ _ (fun _ => 0)
      hω stable avoid (fun i => by rw [arg];exact mem _) hq hs.fin HasPrimeSum.zero.fin
      ?_ ?_ (by rw [HasPrimeSum.zero.eq,add_zero];exact large)
    · intro i σ
      obtain ⟨Y,sy,ry⟩ := pair_root h h' hx σ i
      have eq : ‖Y‖ = √(B.natAbs:ℝ) := by
        have hsq : ‖Y‖^2 = (B.natAbs:ℝ) := by rw [← norm_pow,sy];simp
        rw [← hsq,Real.sqrt_sq (norm_nonneg _)]
      unfold F at ry
      have sp : Selected (8*‖Y‖) α := by rwa [eq]
      have k := OcticArch.arch ry (by rwa [eq]) sp
      obtain ⟨u,z⟩ := QuarticGlobal.scaled α sel.1 (pair_nz h h' i) (ha i) σ
      rw [u,z,show (Shape.hex.n : ℝ)=3 by norm_num [Shape.n],
          ← rpow_mul (norm_nonneg _),← rpow_mul (norm_nonneg _)]
      rwa [eq] at k
    · intro p σ
      obtain ⟨d,localD,total⟩ := localScores p σ
      have hp := pad h h' hx α sel.1 sel.2.1 a ha p σ
      refine ⟨d,fun i => ⟨?_,(hp i).2⟩,?_⟩
      · rw [← map_div₀,arg]
        exact localD i
      · rw [show Fintype.card (Bool × Fin 4)=8 by simp,Nat.cast_ofNat,Finset.sum_add_distrib]
        have corr : (∑ i, Shape.hex.padMin (σ (a i)) (σ (a i / pair w v i))) =
            (2/3*((α:ℝ)-1)) * (6*(if p.val=3 then 1 else 0)) := by
          rw [← pair_sum h h' p σ,Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (hp i).1
        rw [corr]
        linarith only [total]
  rw [hs.eq,Shape.delta,show ((Shape.hex.e):ℝ) = 1 by norm_num [Shape.e],
      show (4:ℝ)-1^2=3 by norm_num,log_sqrt (by norm_num),
      show (Shape.hex.n:ℝ)=3 by norm_num [Shape.n]] at cmp
  have largeR : 0 < (R.card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,mem (true,0)⟩)
  have card' : (R.card:ℝ) ≤ 16 := by exact_mod_cast card
  have le : log (3*R.card/2) + budget q ≤ log 24 + budget q :=
    add_le_add_left (log_le_log (by positivity) (by linarith)) _
  have cm := max_le_max (le_refl (0:ℝ)) le
  rw [log_mul (by norm_num) (by positivity),log_sqrt bp.le] at payment
  unfold content at payment
  linarith only [payment,cmp,cm]

end
end OcticGlobal
#print axioms OcticGlobal.bound

