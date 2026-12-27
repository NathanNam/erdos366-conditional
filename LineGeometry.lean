import Bridge366
import DetHeight

/-! A primitive integral flag determines its first row up to sign.
The local contact with this rational line is nonnegative and, on
the corresponding chart, is exactly the depth of the fitted slope. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type} [Field E] [NumberField E]

def sameLine (a b : Flag) : Prop := a.i*b.j = a.j*b.i

theorem same_sign {a b : Flag} (h : sameLine a b) :
    (a.i = b.i ∧ a.j = b.j) ∨ (a.i = -b.i ∧ a.j = -b.j) := by
  unfold sameLine at h
  let r := a.i*b.l-a.j*b.k
  have hi : r*b.i = a.i := by
    unfold r
    linear_combination a.i*b.det + b.k*h
  have hj : r*b.j = a.j := by
    unfold r
    linear_combination a.j*b.det + b.l*h
  have hu : IsUnit r := by
    refine isUnit_iff_exists_inv.mpr ⟨b.i*a.l-b.j*a.k,?_⟩
    rw [mul_sub,← mul_assoc,← mul_assoc,hi,hj,a.det]
  rcases Int.isUnit_eq_one_or hu with hr|hr
  · left
    exact ⟨by simpa [hr] using hi.symm,by simpa [hr] using hj.symm⟩
  · right
    exact ⟨by simpa [hr] using hi.symm,by simpa [hr] using hj.symm⟩

theorem same_height {a b : Flag} (h : sameLine a b) : flagHeight a = flagHeight b := by
  have he : a.form = b.form := by
    rcases same_sign h with ⟨hi,hj⟩|⟨hi,hj⟩ <;> simp [Flag.form,hi,hj]
  rw [flagHeight,flagHeight,a.normSq_formula,b.normSq_formula,he]

def contactAt (a : Flag) (p : Nat.Primes) (v : PPlace E p.val) (x y : E) :=
  logSize p v x y - Real.log (v.val.abv ((a.i:E)*y-a.j*x))

theorem same_contact {a b : Flag} (h : sameLine a b)
    (p : Nat.Primes) (v : PPlace E p.val) (x y : E) :
    contactAt a p v x y = contactAt b p v x y := by
  unfold contactAt
  rcases same_sign h with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [hi,hj]
  · have hd : (a.i:E)*y-a.j*x = -((b.i:E)*y-b.j*x) := by
      rw [hi,hj,Int.cast_neg,Int.cast_neg]
      ring
    rw [hd,← norm_atPlace,← norm_atPlace,map_neg,norm_neg]

theorem contact_nonneg (a : Flag) {x y : E} (h : Nonrational x y)
    (p : Nat.Primes) (v : PPlace E p.val) : 0 ≤ contactAt a p v x y := by
  rw [contactAt,logSize,← norm_atPlace,← norm_atPlace,← norm_atPlace,sub_nonneg]
  apply Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff (atPlace p v) (atPlace p v).injective).mpr (det_ne a h)))
  rw [map_sub,map_mul,map_mul,map_intCast,map_intCast,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg,norm_mul,norm_mul]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (Flag.int_bound p a.i)).trans
      (le_max_right ..))
    ((mul_le_of_le_one_left (norm_nonneg _) (Flag.int_bound p a.j)).trans
      (le_max_left ..))

theorem contact_depth {a : Flag} {x y : E} {p : Nat.Primes} {v : PPlace E p.val}
    {t : Test p} (h : Nonrational x y)
    (fit : Fits t (atPlace p v x) (atPlace p v y)) (same : sameLine a t.f) :
    ∃ c : ℝ, VExact p.val t.s c ∧ contactAt a p v x y = c*Real.log p.val := by
  obtain ⟨A,ha⟩ := fit.1
  have hd : atPlace p v ((t.f.i:E)*y-t.f.j*x) = A*t.s := by
    rw [map_sub,map_mul,map_mul,map_intCast,map_intCast,← ha.2.2.1,← ha.2.2.2]
    linear_combination A*t.s * (t.f.det_cast (K:=ℂ_[p]))
  have hn : A*t.s ≠ 0 := by
    rw [← hd]
    exact (map_ne_zero_iff (atPlace p v) (atPlace p v).injective).mpr (det_ne t.f h)
  have hs := right_ne_zero_of_mul hn
  obtain ⟨c,hc⟩ := VExact.exists (p:=p.val) hs
  refine ⟨c,hc,?_⟩
  rw [same_contact same,contactAt,logSize,← norm_atPlace,← norm_atPlace,← norm_atPlace,
    chart_content ha,hd,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha.1)
      (norm_ne_zero_iff.mpr hs),hc,Real.log_rpow (by exact_mod_cast p.prop.pos)]
  ring

end
end Global366
#print axioms Global366.same_height
#print axioms Global366.contact_nonneg
#print axioms Global366.contact_depth
