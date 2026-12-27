import Sharp
import Words

/-! Explicit witnesses in the common lattice. Multiplication by the current
parameter shifts the first reading into the second. A squared parameter
annihilates both readings at its slot. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p])

theorem axisFirst (j : ℕ) (x : F.A) :
    first F j 1 s (x,0) = F.atShift j x := by
  simp [first_eq]

theorem axisStep (j : ℕ) (x : F.A) :
    first F j 1 s (F.ξ j * x,0) = 0 ∧
      second F j 1 s (F.ξ j * x,0) = F.atShift j x := by
  constructor
  · simp [axisFirst]
  · simp [second,value,Fontaine.atShift_apply]

theorem axisKernel (i : ℕ) (x : F.A) : K F i s ((F.ξ i)^2*x,0) := by
  have h := axisStep F s i (F.ξ i*x)
  rw [← mul_assoc] at h
  simpa [K,sq] using h

theorem axisPair {j : ℕ} {x : F.A} {H : Col F → Prop}
    (hn : F.atShift j x ≠ 0) (hx : H (x,0)) (hy : H (F.ξ j * x,0)) :
    ∃ a, Single F j s H a ∧ Double F j s H (a+a) := by
  obtain ⟨a,ha⟩ := VExact.exists (p:=p.val) hn
  have h := axisStep F s j x
  refine ⟨a,⟨(x,0),hx,?_⟩,⟨(x,0),(F.ξ j * x,0),hx,hy,h.1,?_⟩⟩
  · rwa [axisFirst]
  · rw [axisFirst,h.2]
    exact ha.mul ha

/-- Each word has finite outputs, for every prime, prism and coefficient. -/
theorem words_witness :
    ∃ a b c d e, A2 F s a ∧ A21 F s b ∧ A12 F s c ∧ A22 F s d ∧ A121 F s e := by
  have start' (j : ℕ) : ∃ u, Double F j s (fun _ => True) u := by
    obtain ⟨a,_,ha⟩ := axisPair F s (j:=j) (x:=1) (H:=fun _ => True) (by simp) trivial trivial
    exact ⟨_,ha⟩
  have next' (i j : ℕ) (hij : j ≠ i) :
      ∃ a, Single F j s (K F i s) a ∧ Double F j s (K F i s) (a+a) := by
    apply axisPair F s (x:=F.ξ i^2)
    · rw [map_pow]; exact pow_ne_zero _ (F.atShift_ξ_ne hij)
    · simpa using axisKernel F s i 1
    · rw [mul_comm]
      exact axisKernel F s i (F.ξ j)
  have last' : ∃ w, Single F 2 s (fun Y => K F 1 s Y ∧ first F 0 1 s Y = 0) w := by
    have hn : F.atShift 2 (F.ξ 1^2 * F.ξ 0) ≠ 0 := by
      rw [map_mul,map_pow]
      exact mul_ne_zero (pow_ne_zero _ (F.atShift_ξ_ne (by decide))) (F.atShift_ξ_ne (by decide))
    obtain ⟨w,hw⟩ := VExact.exists (p:=p.val) hn
    exact ⟨w,(F.ξ 1^2 * F.ξ 0,0),⟨axisKernel F s 1 _,by simp [axisFirst]⟩, by rwa [axisFirst]⟩
  obtain ⟨a,ha⟩ := start' 0
  obtain ⟨u,hu⟩ := start' 1
  obtain ⟨b,hb,hd⟩ := next' 0 1 (by decide)
  obtain ⟨v,hv,_⟩ := next' 1 0 (by decide)
  obtain ⟨w,hw⟩ := last'
  exact ⟨a,_,_,_,_,ha,⟨a,b,ha,hb,rfl⟩,⟨u,v,hu,hv,rfl⟩,
    ⟨a,b+b,ha,hd,rfl⟩,⟨u,v,w,hu,hv,hw,rfl⟩⟩

end
end Read366
#print axioms Read366.axisStep
#print axioms Read366.axisKernel
#print axioms Read366.axisPair
#print axioms Read366.words_witness
