import Concentration
import MarkOrbit

/-! The half-mass stability condition for one constant nonrational
mark. Flags contribute their weighted local masses along rational
lines. The marked mass is divided equally among distinct conjugates. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {E : Type} [Field E] [NumberField E] {x y u v : E} {T : Family E}

def flagMassAt (T : Family E) (p : Nat.Primes) :=
  ∑ w : PPlace E p.val, w.place.weight * ((T p w).w * Real.log p.val)

def flagMass (T : Family E) := ∑' p, flagMassAt T p

def lineFlagAt (u v : E) (T : Family E) (p : Nat.Primes) :=
  ∑ w : PPlace E p.val, w.place.weight *
    (if u * (T p w).f.j = v * (T p w).f.i then (T p w).w * Real.log p.val else 0)

def lineFlagMass (u v : E) (T : Family E) := ∑' p, lineFlagAt u v T p

theorem flagMass_sum (ht : Wdata x y T) : HasSum (flagMassAt T) (flagMass T) := by
  obtain ⟨S,hS⟩ := ht.2
  exact (hasSum_sum_of_ne_finset_zero (s:=S) (f:=flagMassAt T)
    (fun p hp => by simp [flagMassAt,hS p hp])).summable.hasSum

theorem lineFlagMass_sum (u v : E) (ht : Wdata x y T) :
    HasSum (lineFlagAt u v T) (lineFlagMass u v T) := by
  obtain ⟨S,hS⟩ := ht.2
  exact (hasSum_sum_of_ne_finset_zero (s:=S) (f:=lineFlagAt u v T)
    (fun p hp => by simp [lineFlagAt,hS p hp])).summable.hasSum

theorem flagMass_nonneg (ht : Wdata x y T) : 0 ≤ flagMass T :=
  tsum_nonneg fun p => sum_nonneg fun w _ => mul_nonneg (Place.weight_pos _).le
    (mul_nonneg (ht.1 p w).2.1 (Real.log_natCast_nonneg _))

private theorem line_iff {a : Flag} (hne : u ≠ 0 ∨ v ≠ 0)
    (ha : u * a.j = v * a.i) (b : Flag) :
    u * b.j = v * b.i ↔ sameLine a b := by
  let c := u*a.l-v*a.k
  have hi : c*a.i = u := by
    unfold c
    linear_combination u * (a.det_cast (K:=E)) + (a.k:E) * ha
  have hj : c*a.j = v := by
    unfold c
    linear_combination v * (a.det_cast (K:=E)) + (a.l:E) * ha
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hi hj
    exact hne.elim (fun h => h hi.symm) (fun h => h hj.symm)
  rw [← hi,← hj,mul_assoc,mul_assoc,mul_right_inj' hc]
  unfold sameLine
  exact_mod_cast Iff.rfl

theorem excess_line (ht : Wdata x y T) (hne : u ≠ 0 ∨ v ≠ 0)
    (a : Flag) (ha : u * a.j = v * a.i) :
    excessMass a T = 2 * lineFlagMass u v T - flagMass T := by
  apply (excess_sum a ht).unique
  have he := ((lineFlagMass_sum u v ht).mul_left 2).sub (flagMass_sum ht)
  refine he.congr_fun (fun p => ?_)
  unfold excessAt flagMassAt lineFlagAt
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [signedWeight]
  simp only [line_iff hne ha]
  split <;> ring

def lineMarkMass (x y u v : E) : ℝ :=
  if v ≠ 0 ∧ u/v ∈ orbitSet x y then mass / (orbitSet x y).card else 0

/-- The source half-mass test, including the line at infinity and equality.
For the fixed order profile the whole marked mass is 4/3. -/
def Stable (x y : E) (T : Family E) : Prop :=
  ∀ u v : E, u ≠ 0 ∨ v ≠ 0 →
    lineFlagMass u v T + lineMarkMass x y u v ≤ (flagMass T + mass)/2

theorem lineMarkMass_flag (h : Nonrational x y) (a : Flag) (ha : u*a.j = v*a.i) :
    lineMarkMass x y u v = 0 := by
  apply ite_eq_right
  rintro ⟨hv,hz⟩
  exact orbit_no_flag h hv hz a ha

private theorem no_flag_mass (T : Family E) (h : ¬∃ a : Flag, u*a.j = v*a.i) :
    lineFlagMass u v T = 0 := by
  have hn (a : Flag) : u*a.j ≠ v*a.i := fun he => h ⟨a,he⟩
  simp [lineFlagMass,lineFlagAt,hn]

private theorem flag_nonzero (a : Flag) : (a.i:E) ≠ 0 ∨ (a.j:E) ≠ 0 := by
  by_contra! he
  have hd := a.det_cast (K:=E)
  simp [he.1,he.2] at hd

theorem stable_iff [IsGalois ℚ E] (h : Nonrational x y) (ht : Wdata x y T) :
    Stable x y T ↔ ∀ a : Flag, excessMass a T ≤ mass := by
  constructor
  · intro hs a
    have ha : (a.i:E)*a.j = (a.j:E)*a.i := mul_comm _ _
    have hm := hs a.i a.j (flag_nonzero a)
    rw [lineMarkMass_flag h a ha] at hm
    rw [excess_line ht (flag_nonzero a) a ha]
    linarith only [hm]
  · intro hs u v hne
    by_cases ha : ∃ a : Flag, u*a.j = v*a.i
    · obtain ⟨a,ha⟩ := ha
      have hm := hs a
      rw [excess_line ht hne a ha] at hm
      rw [lineMarkMass_flag h a ha]
      linarith only [hm]
    rw [no_flag_mass T ha,zero_add]
    have hv := flagMass_nonneg ht
    have hmass : 0 ≤ mass := by norm_num [mass]
    suffices lineMarkMass x y u v ≤ mass/2 by linarith
    unfold lineMarkMass
    split
    · exact div_le_div_of_nonneg_left hmass (by norm_num) (by exact_mod_cast orbit_card h)
    · exact div_nonneg hmass (by norm_num)

theorem unstable_estimate [IsGalois ℚ E] (h : Nonrational x y) (ht : Wdata x y T)
    (hs : ¬ Stable x y T) : estimate x y T := by
  rw [stable_iff h ht] at hs
  push Not at hs
  obtain ⟨a,ha⟩ := hs
  exact concentrated h ht a ha.le

end
end Global366
#print axioms Global366.flagMass_sum
#print axioms Global366.lineFlagMass_sum
#print axioms Global366.flagMass_nonneg
#print axioms Global366.excess_line
#print axioms Global366.lineMarkMass_flag
#print axioms Global366.stable_iff
#print axioms Global366.unstable_estimate
