import Bridge366

/-! Local behavior of the Gaussian point (1,i). At 2, the ordinary
    product rule on i² loses a unit of precision. The relation
    (i−1)² = −2i gives a product error divisible by 2 on both sides. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 Fontaine93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {p : Nat.Primes} (F : Fontaine p)
variable {i x y : ℂ_[p]} {a b : ℝ} {t : Test p}

theorem gaussianUnit (hi : i^2 = -1) : VExact p.val i 0 := by
  have h : VExact p.val (i^2) 0 := by rw [hi]; exact VExact.one.neg
  simpa using h.of_pow (by decide)

theorem gaussianDiff (hp : p.val = 2) (hi : i^2 = -1) :
    VExact p.val (i-1) (1/2) := by
  have h : VExact p.val ((i-1)^2) 1 := by
    rw [show (i-1)^2=(-2)*i by linear_combination hi]
    simpa using (Binary.two hp).neg.mul (gaussianUnit hi)
  simpa using h.of_pow (by decide)

private theorem jetProduct (hx : VBound p.val x a) (hy : VBound p.val y b) :
    VBound p.val (F.D (x*y)-x*F.D y-y*F.D x) (a+b) := by
  have h := F.D_mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem gaussianJet (hp : p.val = 2) (hi : i^2 = -1) :
    VExact p.val (F.D i) (-1) := by
  have v := gaussianUnit hi
  have v2 := Binary.two hp
  have vu := gaussianDiff hp hi
  have d2 : F.D 2 = 1 := by
    rw [← show (p.val:ℂ_[p]) = 2 by exact_mod_cast hp]
    exact Dp F
  have dm : VBound p.val (F.D (-2)+1) 1 := by
    have e := add_err F v2.bound v2.neg.bound
    rw [add_neg_cancel,F.D_zero,d2] at e
    apply e.neg.congr
    ring
  have e1 := jetProduct F vu.bound vu.bound
  have e2 := jetProduct F v2.neg.bound v.bound
  rw [show (i-1)*(i-1)=(-2)*i by linear_combination hi,
    show (1/2:ℝ)+1/2=1 by norm_num] at e1
  rw [add_zero] at e2
  have e3 := v.bound.mul dm
  rw [zero_add] at e3
  have e4 := D_shift F (vu.bound.mono (show (0:ℝ) ≤ 1/2 by norm_num))
    (integralOne F).1 (integralOne F).2
  rw [sub_add_cancel] at e4
  have e5 := ((v2.bound.mul vu.bound).mul e4).mono (show (1:ℝ) ≤ 1+1/2+0 by norm_num)
  have h : VBound p.val (2*i*F.D i + i) 1 := by
    apply (((e2.sub e1).add e3).add e5).congr
    ring
  have dv := v.neg.add_of_lt h (by norm_num)
  rw [show -i + (2*i*F.D i+i) = 2*i*F.D i by ring] at dv
  have u := v2.mul v
  simpa only [mul_div_cancel_left₀ _ u.ne,add_zero,zero_sub] using dv.div u

private theorem gaussianAffine (hx : VBound p.val x 0) (u v : ℤ) :
    VBound p.val (F.D ((u:ℂ_[p])*x+v)-u*F.D x) 0 := by
  have hu := integralInt F u
  have hv := integralInt F v
  have err := jetProduct F hu.1 hx
  have h := hx.mul hu.2
  have h0 : VBound p.val ((u:ℂ_[p])*x) 0 := by simpa using hu.1.mul hx
  have r := D_shift F h0 hv.1 hv.2
  rw [add_zero] at err h
  apply (r.add (err.add h)).congr
  ring

private theorem intGap (p : Nat.Primes) (n : ℤ) :
    VExact p.val (n:ℂ_[p]) 0 ∨ VBound p.val (n:ℂ_[p]) 1 := by
  by_cases h : n=0
  · right
    rw [h,Int.cast_zero]
    exact VBound.zero
  have v : VExact p.val (n:ℂ_[p]) (padicValInt p.val n) := by
    simpa [PadicComplex.coe_eq] using (VExact.intCast (p:=p.val) h).coe
  by_cases z : padicValInt p.val n=0
  · left
    simpa only [z,Nat.cast_zero] using v
  · right
    exact v.bound.mono (by exact_mod_cast (show 1 ≤ padicValInt p.val n by omega))

theorem gaussianNumerator (f : Flag) (hp : p.val=2) (hi : i^2 = -1) :
    VExact p.val (f.i*i-f.j) 0 ∨ VExact p.val (f.i*i-f.j) (1/2) := by
  have vu := gaussianDiff hp hi
  have intBound (n : ℤ) : VBound p.val (n:ℂ_[p]) 0 := by
    simpa [VBound] using Flag.int_bound p n
  rw [show (f.i:ℂ_[p])*i-f.j = ((f.i-f.j:ℤ):ℂ_[p]) + f.i*(i-1) by push_cast;ring]
  rcases intGap p (f.i-f.j) with h|h
  · exact Or.inl (h.add_of_lt ((intBound f.i).mul vu.bound) (by norm_num))
  have vi : VExact p.val (f.i:ℂ_[p]) 0 := by
    rcases intGap p f.i with vi|vi
    · exact vi
    have m : VBound p.val (1:ℂ_[p]) (1+0) := by
      apply ((vi.mul (intBound (f.l-f.k))).add (h.mul (intBound f.k))).congr
      push_cast
      linear_combination -(f.det_cast (K:=ℂ_[p]))
    have bad := (VExact.one (p:=p.val) (K:=ℂ_[p])).bound_iff.mp m
    norm_num at bad
  right
  rw [add_comm]
  simpa only [zero_add] using (vi.mul vu).add_of_lt h (by norm_num)

theorem gaussianCoordinates (hi : i^2 = -1) (ht : Fits t 1 i) :
    ∃ A : ℂ_[p], VExact p.val A 0 ∧ A = ((-t.f.k:ℤ):ℂ_[p])*i+t.f.l ∧
      A*t.s = t.f.i*i-t.f.j ∧ VExact p.val ((t.f.i:ℂ_[p])+t.s*t.f.k) 0 := by
  obtain ⟨A,hA⟩ := ht.1
  have h : VExact p.val A 0 := by
    have z : ‖i‖=1 := by simpa [VExact] using gaussianUnit hi
    simp only [VExact,neg_zero,Real.rpow_zero,← chart_content hA,norm_one,z,max_self]
  have he : VExact p.val (A*((t.f.i:ℂ_[p])+t.s*t.f.k)) 0 := by
    rw [hA.2.2.1]
    exact VExact.one
  refine ⟨A,h,?_,?_,by simpa only [mul_div_cancel_left₀ _ h.ne,sub_zero] using he.div h⟩
  · push_cast
    linear_combination -A * (t.f.det_cast (K:=ℂ_[p])) +
      t.f.l * hA.2.2.1 - t.f.k * hA.2.2.2
  · linear_combination -A*t.s * (t.f.det_cast (K:=ℂ_[p])) +
      t.f.i * hA.2.2.2 - t.f.j * hA.2.2.1

theorem gaussianMultiplier (hi : i^2 = -1) (ht : Fits t 1 i) :
    ∃ A : ℂ_[p], VExact p.val A 0 ∧ VExact p.val ((t.f.i:ℂ_[p])+t.s*t.f.k) 0 ∧
      VBound p.val (A*F.D t.s - (t.f.i+t.s*t.f.k)*F.D i) 0 := by
  obtain ⟨A,hA,ha,hb,hu⟩ := gaussianCoordinates hi ht
  have hs := ht.1.choose_spec.2.1
  have hi0 := (gaussianUnit hi).bound
  have da := gaussianAffine F hi0 (-t.f.k) t.f.l
  have db := gaussianAffine F hi0 t.f.i (-t.f.j)
  rw [← ha,Int.cast_neg] at da
  rw [Int.cast_neg,← sub_eq_add_neg,← hb] at db
  have err := jetProduct F hA.bound hs
  rw [add_zero] at err
  have k := hs.mul da
  rw [add_zero] at k
  refine ⟨A,hA,hu,?_⟩
  apply ((db.sub err).sub k).congr
  ring

theorem gaussianDepth (hp : p.val=2) (hi : i^2 = -1) (ht : Fits t 1 i) :
    (VExact p.val t.s 0 ∨ VExact p.val t.s (1/2)) ∧ VExact p.val (F.D t.s) (-1) := by
  constructor
  · obtain ⟨A,hA,_,hb,_⟩ := gaussianCoordinates hi ht
    rcases gaussianNumerator t.f hp hi with h|h <;> rw [← hb] at h
    · exact Or.inl (by simpa only [mul_div_cancel_left₀ _ hA.ne,sub_zero] using h.div hA)
    · exact Or.inr (by simpa only [mul_div_cancel_left₀ _ hA.ne,sub_zero] using h.div hA)
  obtain ⟨A,hA,hu,h⟩ := gaussianMultiplier F hi ht
  have v := (hu.mul (gaussianJet F hp hi)).add_of_lt h (by norm_num)
  rw [add_sub_cancel,zero_add] at v
  simpa only [mul_div_cancel_left₀ _ hA.ne,sub_zero] using v.div hA

theorem gaussianOddJet (hp : p.val ≠ 2) (hi : i^2 = -1) :
    VBound p.val (F.D i) 0 := by
  have vu := gaussianUnit hi
  have v2 : VExact p.val (2:ℂ_[p]) 0 := by
    have h := (VExact.prime (p:=p.val) Nat.prime_two).coe
    simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat,ite_eq_right hp] using h
  have m := jetProduct F vu.bound vu.bound
  rw [← sq,hi,zero_add] at m
  have d : VBound p.val (F.D (-1)) 0 := by simpa using (integralInt F (-1)).2
  apply (v2.mul vu).cancel_left
  rw [zero_add,zero_add]
  apply (d.sub m).congr
  ring

theorem gaussianOddAt (hp : p.val ≠ 2) (hi : i^2 = -1) (ht : Fits t 1 i) :
    VBound p.val (F.D t.s) 0 := by
  obtain ⟨A,hA,hu,h⟩ := gaussianMultiplier F hi ht
  have b := hu.bound.mul (gaussianOddJet F hp hi)
  rw [zero_add] at b
  apply hA.cancel_left
  simpa using h.add b

theorem gaussianOdd (hp : p.val ≠ 2) (hi : i^2 = -1) (ht : Fits t 1 i) :
    VBound p.val ((prism p).D t.s) 0 :=
  gaussianOddAt (prism p) hp hi ht

end
end Global366
#print axioms Global366.gaussianUnit
#print axioms Global366.gaussianDiff
#print axioms Global366.gaussianJet
#print axioms Global366.gaussianNumerator
#print axioms Global366.gaussianCoordinates
#print axioms Global366.gaussianMultiplier
#print axioms Global366.gaussianDepth
#print axioms Global366.gaussianOddJet
#print axioms Global366.gaussianOddAt
#print axioms Global366.gaussianOdd
