import ChangeBridgeDefs

/-! The first phase of the ordered symmetric-power computation and
the coefficient comparison on the same integral columns. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
    {d n : ℕ} {q : ℚ} {U : F.A} (X : Model F s Q d) (hU : RationalShift F q U)

private theorem first_dot (j : Fin 8) (r : Fin (n+1)) (u : ℕ → F.A) :
    dot ((modelRows X hU n).row (j,r)) (fun l => u l.val) =
      applyRow n (mat n (shifted F X.T U j)) r.val u :=
  Fin.sum_univ_eq_sum_range (fun t => mat n (shifted F X.T U j) r.val t * u t) _

private theorem first_kernel (a : Fin 8 → ℕ) (i : Fin 8) (b : ℕ) (l : Fin (n+1))
    (h : b < l.val) (u : ℕ → F.A) :
    (fun t => u t.val) ∈ (modelRows X hU n).ker (firstCount a i b l.val) ↔
      prefixKernel (points F 8) n (shifted F X.T U) a u ∧
      rawBefore (points F 8 i) n (a i) (mat n (shifted F X.T U i)) b l.val u := by
  let cond (j : Fin 8) (r : ℕ) :=
    (points F 8 j).ξ ^ (r * a j + if j = i then min b r + (if l.val < r then 1 else 0) else 0) ∣
      applyRow n (mat n (shifted F X.T U j)) r u
  have he : (fun t => u t.val) ∈ (modelRows X hU n).ker (firstCount a i b l.val) ↔
      ∀ j, ∀ r ≤ n, cond j r := by
    constructor
    · intro hk j r hr
      have hp := hk (j,⟨r,Nat.lt_succ_iff.mpr hr⟩)
      rw [first_dot X hU] at hp
      exact hp
    · intro hk
      rintro ⟨j,r⟩
      rw [first_dot X hU]
      exact hk j r.val (Nat.lt_succ_iff.mp r.isLt)
  rw [he]
  constructor
  · intro hk
    refine ⟨fun j r hr => ?_,fun r hr => ?_,fun r hl hr => ?_⟩
    · exact (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hk j r hr)
    · have hp := hk i r hr
      simp only [cond,ite_true] at hp
      rw [← Nat.add_assoc] at hp
      exact (pow_dvd_pow _ (Nat.le_add_right _ _)).trans hp
    · simpa only [cond,ite_true,ite_eq_left hl,min_eq_left (h.trans hl).le] using hk i r hr
  · rintro ⟨hk,hb,hc⟩ j r hr
    by_cases hj : j = i
    · subst j
      by_cases hl : l.val < r
      · simpa only [cond,ite_true,ite_eq_left hl,min_eq_left (h.trans hl).le] using hc r hl hr
      · simpa only [cond,ite_true,ite_eq_right hl,add_zero] using hb r hr
    · simpa only [cond,ite_eq_right hj,add_zero] using hk j r hr

private theorem first_read (a : Fin 8 → ℕ) (i : Fin 8) (b : ℕ) (l : Fin (n+1))
    (h : b < l.val) (u : ℕ → F.A) (v : F.A)
    (hv : applyRow n (mat n (shifted F X.T U i)) l.val u =
      (points F 8 i).ξ ^ (l.val*a i+b)*v) :
    (modelRows X hU n).read (i,l) (firstCount a i b l.val (i,l)) (fun t => u t.val) =
      (points F 8 i).θ v / ((points F 8 i).θ (denominators F X.V U i)) ^ n := by
  have he : firstCount a i b l.val (i,l) = l.val*a i + b := by
    simp [firstCount,min_eq_left h.le]
  rw [he]
  have hd : dot ((modelRows X hU n).row (i,l)) (fun t => u t.val) =
      ((modelRows X hU n).pt (i,l)).ξ^(l.val*a i+b)*v :=
    (first_dot X hU i l u).trans hv
  rw [(modelRows X hU n).read_at hd,← map_pow]
  rfl

theorem first_values (a : Fin 8 → ℕ) (i : Fin 8) (b : ℕ) (l : Fin (n+1)) (h : b < l.val) :
    (modelRows X hU n).values (firstCount a i b l.val) (i,l) =
      originalValues (points F 8) (denominators F X.V U) n (shifted F X.T U) a i b l.val := by
  ext z
  constructor
  · rintro ⟨w,hw,hn,hz⟩
    let u : ℕ → F.A := fun t => if ht : t < n+1 then w ⟨t,ht⟩ else 0
    have he : (fun t : Fin (n+1) => u t.val) = w := by
      funext t
      simp only [u,dite_eq_left t.isLt]
    rw [← he] at hw hn hz
    obtain ⟨ha,hb⟩ := (first_kernel X hU a i b l h u).mp hw
    have hp := hb.1 l.val (Nat.lt_succ_iff.mp l.isLt)
    rw [min_eq_left h.le] at hp
    obtain ⟨v,hv⟩ := hp
    rw [first_read X hU a i b l h u v hv] at hn hz
    exact ⟨u,ha,hb,v,hv,fun e => hn (by rw [e,zero_div]),hz⟩
  · rintro ⟨u,ha,hb,v,hv,hn,hz⟩
    refine ⟨_,(first_kernel X hU a i b l h u).mpr ⟨ha,hb⟩,?_,?_⟩
    · rw [first_read X hU a i b l h u v hv]
      exact div_ne_zero hn (pow_ne_zero _ (X.den_ne hU i))
    · rw [first_read X hU a i b l h u v hv]
      exact hz

end
end Global366.Change
#print axioms Global366.Change.first_values
