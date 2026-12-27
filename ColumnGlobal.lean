import LineGeometry
import ColumnBound

/- For a fixed rational line, compare each local gain with the
determinant contact. The excess is its mass minus all other flag mass. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {T : Family E} {x y : E}

def signedWeight (a : Flag) (t : Test p) : ℝ :=
  if sameLine a t.f then t.w * Real.log p.val else -(t.w * Real.log p.val)

def excessAt (a : Flag) (T : Family E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight * signedWeight a (T p v)

def excessMass (a : Flag) (T : Family E) := ∑' p, excessAt a T p

def totalCost (T : Family E) := ∑' p, sourceCost T p

theorem excess_sum (a : Flag) (ht : Wdata x y T) :
    HasSum (excessAt a T) (excessMass a T) := by
  obtain ⟨S,hS⟩ := ht.2
  exact (hasSum_sum_of_ne_finset_zero (s:=S) (f:=excessAt a T)
    (fun p hp => by simp [excessAt,signedWeight,hS p hp])).summable.hasSum

theorem cost_sum (ht : Wdata x y T) : HasSum (sourceCost T) (totalCost T) := by
  obtain ⟨S,hS⟩ := ht.2
  exact (hasSum_sum_of_ne_finset_zero (s:=S) (f:=sourceCost T)
    (fun p hp => by simp [sourceCost,hS p hp])).summable.hasSum

theorem height_flag_pos (a : Flag) : 0 < flagHeight a := by
  rw [flagHeight,a.height]
  exact a.height_pos

theorem cost_covers (a : Flag) (ht : Wdata x y T) :
    excessMass a T * flagHeight a ≤ totalCost T := by
  apply hasSum_le _ ((excess_sum a ht).mul_right _) (cost_sum ht)
  intro p
  unfold excessAt sourceCost
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  rw [mul_assoc,remove_cap]
  apply mul_le_mul_of_nonneg_left _ (Place.weight_pos v.place).le
  unfold signedWeight
  split
  · next h => rw [same_height h]
  · have hw := mul_nonneg (ht.1 p v).2.1 (Real.log_natCast_nonneg p.val)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (height_flag_pos a).le)
      (mul_nonneg hw (height_flag_pos _).le)

theorem column_at (a : Flag) (h : Nonrational x y) (ht : Wdata x y T)
    (p : Nat.Primes) (v : PPlace E p.val) :
    D (T p v)*Real.log p.val - Cprime p/2 ≤
      mass*contactAt a p v x y + Cprime p/2 - signedWeight a (T p v)*Bsource/2 := by
  have fit := ht.1 p v
  unfold signedWeight
  split
  · next hh =>
      obtain ⟨c,hc,he⟩ := contact_depth h fit hh
      rw [he]
      have hv := column_log (a:=-1) fit (Or.inr ⟨hc,rfl⟩)
      linarith only [hv]
  · have hv := column_log (a:=1) (c:=0) fit (Or.inl ⟨rfl,rfl⟩)
    have hd := mul_nonneg (show 0≤mass by norm_num [mass]) (contact_nonneg a h p v)
    linarith only [hv,hd]

theorem column_prime (a : Flag) (h : Nonrational x y) (ht : Wdata x y T) (p : Nat.Primes) :
    sourceGain T p ≤ mass*detAt a x y p + Cprime p/2 - excessAt a T p * Bsource/2 := by
  have he := sum_le_sum (s:=univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (column_at a h ht p v) (Place.weight_pos v.place).le)
  have hv : Cprime p/2 = ∑ v : PPlace E p.val, v.place.weight * (Cprime p/2) := by
    rw [← Finset.sum_mul,sum_weights,one_mul]
  apply he.trans
  apply le_of_eq
  conv_rhs => lhs; rhs; rw [hv]
  unfold detAt excessAt
  rw [mul_sum,sum_mul,Finset.sum_div,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  unfold contactAt
  ring

/-- Single-column estimate with the determinant term still exposed. -/
theorem column_sum (a : Flag) (h : Nonrational x y) (ht : Wdata x y T)
    {G : ℝ} (hg : HasSum (sourceGain T) G) :
    G ≤ mass * (∑' p, detAt a x y p) + Profile366.contact/2 - excessMass a T * Bsource/2 := by
  exact hasSum_le (column_prime a h ht) hg
    ((((detHeight a h).1.hasSum.mul_left mass).add (allContact.div_const 2)).sub
      (((excess_sum a ht).mul_right Bsource).div_const 2))

theorem column_height (a : Flag) (h : Nonrational x y) (ht : Wdata x y T)
    {G : ℝ} (hg : HasSum (sourceGain T) G) :
    G ≤ mass*(flagHeight a+projective x y)+Profile366.contact/2 - excessMass a T * Bsource/2 := by
  have hd := mul_le_mul_of_nonneg_left (detHeight a h).2 (show 0 ≤ mass by norm_num [mass])
  linarith only [column_sum a h ht hg,hd]

end
end Global366
#print axioms Global366.cost_covers
#print axioms Global366.column_prime
#print axioms Global366.column_sum
#print axioms Global366.column_height
