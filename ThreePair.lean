import ThreeCount

/-! The two signs of X give opposite close branches. -/
namespace Fontaine93
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p)
variable {a : ℤ} {X ε ε' : ℂ_[p]} {m : ℝ}

theorem Ternary.opposite (hp : p.val=3) (hm : 0<m)
    (he : ε^2=1) (he' : ε'^2=1) (hx : VExact p.val (X+ε) m)
    (hx' : VExact p.val (-X+ε') m) : ε' = -ε := by
  have h : ε ≠ ε' := by
    intro e
    subst ε'
    have hr := hx.bound.add hx'.bound
    rw [show X+ε+(-X+ε)=2*ε by ring] at hr
    have h0 := ((two hp).mul (unitSign he)).bound_iff.mp hr
    linarith
  have rel : (ε-ε')*(ε+ε')=0 := by linear_combination he-he'
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp rel).resolve_left (sub_ne_zero.mpr h))

theorem threePair (hp : p.val=3) (hm : 3 ≤ m)
    (ha : VExact p.val (a:ℂ_[p]) m) (hX : X^2=(a:ℂ_[p])+1) :
    ∃ ε : ℂ_[p], ε^2=1 ∧ VExact p.val (X+ε) m ∧
      (∀ t : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → Ternary.Branch F ε t m) ∧
      (∀ t : ℂ_[p], t^4-8*(-X)*t^3+18*t^2-27=0 → Ternary.Branch F (-ε) t m) := by
  obtain ⟨ε,he,hx,h⟩ := threeA F hp hm ha hX
  obtain ⟨ε',he',hx',h'⟩ := threeA F hp hm ha (X:=-X) (by rw [neg_sq,hX])
  rw [Ternary.opposite hp (by linarith) he he' hx hx'] at h'
  exact ⟨ε,he,hx,h,h'⟩

theorem Ternary.tagged {T : Fin 4 → ℂ_[p]} (hp : p.val=3)
    (hT : ∀ z, z^4-8*X*z^3+18*z^2-27=∏ i, (z-T i))
    (h : ∀ t : ℂ_[p], t^4-8*X*t^3+18*t^2-27=0 → Branch F ε t m) :
    ∃ i : Fin 4,
      (VExact p.val (T i) 0 ∧ VExact p.val (T i-ε) m ∧ VBound p.val (F.D (T i-ε)) (m-1)) ∧
      ∀ j : Fin 4, j ≠ i →
        VExact p.val (T j) 1 ∧ VBound p.val (F.D (T j)) 0 ∧ VExact p.val (T j-1) 0 := by
  have br (i) := h _ (rootAt hT i)
  obtain ⟨i,hi,uni⟩ := oneUnit hp hT (fun j => (br j).casesT)
  exact ⟨i,⟨hi,(br i).unit hi⟩,fun j hj => (br j).nonunit (mt (uni j) hj)⟩

end
end Fontaine93
#print axioms Fontaine93.threePair
#print axioms Fontaine93.Ternary.tagged
