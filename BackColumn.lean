import Bridge366

/-! A single column for the alternate order at zero weight. Multiplying
    by one parameter for each earlier reading kills the required outputs
    and charges exactly the scalar contact on each later slot. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {p : Nat.Primes} (F : Fontaine p) {s : ℂ_[p]} {c : ℝ}

private theorem scalar_value (j : ℕ) (a : F.A) (X : Col F) :
    value F j 1 s (a • X) = F.dual (F.frob j a) * value F j 1 s X := by
  change value F j 1 s (a * X.1,a * X.2) = _
  simp only [value,map_mul]
  ring

private theorem scalar_first (j : ℕ) (a : F.A) (X : Col F) :
    first F j 1 s (a • X) = first F j 1 s X * F.atShift j a := by
  rw [first,scalar_value,fst_mul,F.fst_dual,← Fontaine.atShift_apply,mul_comm]
  rfl

private theorem scalar_step (j : ℕ) (s : ℂ_[p]) (X : Col F) :
    first F j 1 s (F.ξ j • X) = 0 ∧
    second F j 1 s (F.ξ j • X) = first F j 1 s X := by
  simp [first,second,scalar_value]

private theorem scalar_kernel (j : ℕ) (s : ℂ_[p]) (X : Col F) :
    K F j s (F.ξ j ^ 2 • X) := by
  rw [sq,mul_smul]
  exact ⟨(scalar_step F j s _).1,(scalar_step F j s _).2.trans (scalar_step F j s X).1⟩

private theorem scalar_pair {j : ℕ} {H : Col F → Prop} {X : Col F}
    (hv : VExact p.val (first F j 1 s X) c) (hx : H X) (hy : H (F.ξ j • X)) :
    Single F j s H c ∧ Double F j s H (2*c) := by
  obtain ⟨h0,h2⟩ := scalar_step F j s X
  refine ⟨⟨X,hx,hv⟩,X,F.ξ j • X,hx,hy,h0,?_⟩
  rw [h2,two_mul]
  exact hv.mul hv

theorem backAxisWords {X : Col F} (hX : ∀ j, VExact p.val (first F j 1 s X) c) :
    A2 F s (2*c) ∧
    A21 F s (2*c+(c+2)/p.val) ∧
    A12 F s (2*c/p.val+(c+2/p.val)) ∧
    A22 F s (2*c+2*(c+2)/p.val) ∧
    A121 F s (2*c/p.val+(c+2/p.val)+(c+3)/(p.val:ℝ)^2) := by
  have base (j : ℕ) : Double F j s (fun _ => True) (2*c) :=
    (scalar_pair F (H:=fun _ => True) (hX j) trivial trivial).2
  have plus (j : ℕ) : VExact p.val (F.atShift (j+1) (F.ξ j)) 1 := by
    have h := Read366.contact F j (j+1) (up (p:=p) j) (pgt p).ne'
    rwa [min_eq_left (pgt p).le] at h
  have minus : VExact p.val (F.atShift 0 (F.ξ 1)) (1/p.val) := by
    have h := Read366.contact F 1 0 (down (p:=p) 0) (prev_lt p).ne
    rwa [min_eq_right (prev_lt p).le] at h
  have far : VExact p.val (F.atShift 2 (F.ξ 0)) 1 := by
    have hp : (1:ℝ)<(p.val:ℝ)^2 := one_lt_pow₀ (pgt p) (by decide)
    have h := Read366.contact F 0 2 (by rw [pow_zero,mul_one]) hp.ne'
    rwa [min_eq_left hp.le] at h
  have hv : VExact p.val (first F 1 1 s (F.ξ 0 ^ 2 • X)) (c+2) := by
    rw [scalar_first,map_pow]
    simpa only [Nat.cast_ofNat,mul_one] using (hX 1).mul ((plus 0).pow 2)
  obtain ⟨a,b⟩ := scalar_pair F (H:=K F 0 s) hv (scalar_kernel F 0 s X)
    (by rw [smul_comm]; exact scalar_kernel F 0 s _)
  have prev : Single F 0 s (K F 1 s) (c+2/p.val) := by
    refine ⟨_,scalar_kernel F 1 s X,?_⟩
    rw [scalar_first,map_pow]
    simpa only [Nat.cast_ofNat,mul_one_div] using (hX 0).mul (minus.pow 2)
  have last : Single F 2 s (fun Y => K F 1 s Y ∧ first F 0 1 s Y = 0) (c+3) := by
    refine ⟨_,⟨scalar_kernel F 1 s (F.ξ 0 • X),?_⟩,?_⟩
    · rw [smul_comm]
      exact (scalar_step F 0 s _).1
    · rw [scalar_first,scalar_first,map_pow]
      convert ((hX 2).mul far).mul ((plus 1).pow 2) using 1
      push_cast
      ring
  exact ⟨base 0,⟨_,_,base 0,a,rfl⟩,⟨_,_,base 1,prev,rfl⟩,⟨_,_,base 0,b,rfl⟩,
    ⟨_,_,_,base 1,prev,last,rfl⟩⟩

theorem backColumn (hp : p.val=2 ∨ p.val=3) (hc : c=0 ∨ VExact p.val s c) :
    back F s ≤ Profile366.mass*c +
      (Spectral93.dilation p.val + Spectral93.dilation ((p.val:ℝ)^2)) := by
  have col : ∃ X : Col F, ∀ j, VExact p.val (first F j 1 s X) c := by
    rcases hc with rfl|hs
    · exact ⟨(1,0),fun j => by
        rw [axisFirst,map_one]
        exact VExact.one⟩
    · exact ⟨(0,1),fun j => by simpa [first_eq]⟩
  obtain ⟨X,hX⟩ := col
  obtain ⟨a,b,d,e,t⟩ := backAxisWords F hX
  obtain ⟨u,hu⟩ := back_exists_least F s
  unfold back
  rw [hu.csInf_eq]
  apply hu.2
  obtain ⟨q2,q3,q4⟩ := Spectral93.dilation_small
  rcases hp with h|h
  · rw [backSet,ite_eq_left h]
    refine ⟨_,_,_,e,b,t,?_⟩
    norm_num [Profile366.mass,h,q2,q4]
    ring
  · rw [backSet,ite_eq_right (show p.val≠2 by omega)]
    refine ⟨_,_,_,a,b,d,?_⟩
    have q9 := Spectral93.dilation_tail (q:=9) (by norm_num)
    norm_num [Profile366.mass,h,q3,q9]
    ring

end
end Global366
#print axioms Global366.backAxisWords
#print axioms Global366.backColumn
