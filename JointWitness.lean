import JointGains

/-! Each achievable-depth set has a point on the first coordinate axis.
A squared earlier parameter kills both readings in its own slot. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (s : ℂ_[p]) {U : F.A}
variable {x d : ℝ}

def axis (j : ℕ) (a : F.A) := F.dual (F.frob j a)

theorem axis_rep (j : ℕ) (a : F.A) :
    Represents F j U s (a,0) (axis F j (U*a)) := by
  simp [Represents,value,axis,sq,mul_assoc]

theorem axis_kill (i : ℕ) (a : F.A) : K2 F s U i (F.ξ i ^ 2 * a,0) := by
  have z : F.dual F.param ^ 2 = 0 := by
    apply TrivSqZeroExt.ext <;> simp [sq]
  simp [K2,K1,first,second,value,z]

theorem axis_pair {j : ℕ} {a : F.A} {H : Col F → Prop}
    (hn : F.atShift j U ≠ 0) (ha : F.atShift j a ≠ 0) (hx : H (a,0)) (hy : H (F.ξ j*a,0)) :
    ∃ b, JSingle F s U j H b ∧ JDouble F s U j H (b+b) := by
  have ht : F.atShift j (U*a) ≠ 0 := by rw [map_mul];exact mul_ne_zero hn ha
  obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) ht
  have ez : VExact p.val (fst (axis F j (U*a))) b := by
    simpa only [axis,F.fst_dual,Fontaine.atShift_apply] using hb
  have step : axis F j (U*(F.ξ j*a)) = F.dual F.param * axis F j (U*a) := by
    rw [mul_left_comm];simp only [axis,map_mul,F.frob_ξ]
  refine ⟨b,⟨(a,0),_,hx,axis_rep F s j a,ez⟩,⟨(a,0),(F.ξ j*a,0),_,_,hx,hy,
    axis_rep F s j a,axis_rep F s j (F.ξ j*a),?_,?_⟩⟩
  · simp [step]
  · rw [step,DualNumber.snd_mul,F.fst_dual,F.θ_param,F.snd_dual_param,zero_mul,zero_add,
      neg_one_mul,neg_neg]
    exact ez.mul ez

/-- All six words have finite achievable values for every shift that is
nonzero in every slot. The coefficient s may even be nonintegral. -/
theorem joint_witness (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) :
    ∃ a b c d e f, J1 F s U a ∧ J2 F s U b ∧ J21 F s U c ∧ J22 F s U d ∧
      J12 F s U e ∧ J121 F s U f := by
  have hn (i) := (shifted_depth F ht hu i).ne
  obtain ⟨a,ha,ha'⟩ := axis_pair F s (a:=1) (H:=fun _ => True) (hn 0)
    (by simp) trivial trivial
  have n1 : F.atShift 1 (F.ξ 0^2) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ (F.atShift_ξ_ne (by decide))
  obtain ⟨b,hb,hb'⟩ := axis_pair F s (H:=K2 F s U 0) (hn 1) n1
    (by simpa using axis_kill F s (U:=U) 0 1) (by rw [mul_comm];exact axis_kill F s 0 _)
  have h1 : JDouble F s U 1 (K1 F s U 0) (b+b) := by
    obtain ⟨X,Y,z,y,hx,hy,hz,hy',h0,h⟩ := hb'
    exact ⟨X,Y,z,y,hx.1,hy.1,hz,hy',h0,h⟩
  let H : Col F → Prop := fun X => K1 F s U 0 X ∧ K2 F s U 1 X
  have prev (a : F.A) : H (F.ξ 1^2*(F.ξ 0^2*a),0) :=
    ⟨by rw [mul_left_comm];exact (axis_kill F s 0 _).1,axis_kill F s 1 _⟩
  have n2 : F.atShift 2 (F.ξ 1^2*(F.ξ 0^2*1)) ≠ 0 := by
    simp only [mul_one,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ (F.atShift_ξ_ne (by decide)))
      (pow_ne_zero _ (F.atShift_ξ_ne (by decide)))
  obtain ⟨c,hc,_⟩ := axis_pair F s (H:=H) (hn 2) n2 (prev 1)
    (by rw [mul_left_comm,mul_left_comm (F.ξ 2)];exact prev _)
  exact ⟨a,a+a,_,_,_,_,ha,ha',⟨_,_,ha',hb,rfl⟩,⟨_,_,ha',hb',rfl⟩,
    ⟨_,_,ha,h1,rfl⟩,⟨_,_,_,ha,h1,hc,rfl⟩⟩

/-- Explicit lower bounds for arbitrary primes, with no simultaneous bonus.
The only differential input is a finite lower bound on D s. -/
theorem joint_lower (hs : VBound p.val s 0) (hd : VBound p.val (F.D s) d)
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) :
    G 0 x ∈ lowerBounds {a | J1 F s U a} ∧
    H 0 d x ∈ lowerBounds {a | J2 F s U a} ∧
    H 0 d x + G 0 (p.val*x)/p.val ∈ lowerBounds {a | J21 F s U a} ∧
    H 0 d x + H 0 d (p.val*x)/p.val ∈ lowerBounds {a | J22 F s U a} ∧
    G 0 x + H 0 d (p.val*x)/p.val ∈ lowerBounds {a | J12 F s U a} ∧
    G 0 x + H 0 d (p.val*x)/p.val + G 0 ((p.val:ℝ)^2*x)/(p.val:ℝ)^2 ∈
      lowerBounds {a | J121 F s U a} := by
  have hi := usual F le_rfl hs hd
  have h1 : G 0 x ∈ lowerBounds {a | J1 F s U a} := by
    intro a ha
    simpa only [pow_zero,one_mul] using single_shifted F hi ht hu (show J1 F s U a from ha)
  have h2 : H 0 d x ∈ lowerBounds {a | J2 F s U a} := by
    intro a ha
    simpa only [pow_zero,one_mul] using double_shifted F hi ht hu (show J2 F s U a from ha)
  have s1 {a : ℝ} {P : Col F → Prop} (ha : JSingle F s U 1 P a) :
      G 0 (p.val*x)/p.val ≤ a/p.val := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [pow_one] using single_shifted F hi ht hu ha
  have d1 {a : ℝ} {P : Col F → Prop} (ha : JDouble F s U 1 P a) :
      H 0 d (p.val*x)/p.val ≤ a/p.val := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [pow_one] using double_shifted F hi ht hu ha
  refine ⟨h1,h2,?_,?_,?_,?_⟩
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    exact add_le_add (h2 ha) (s1 hb)
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    exact add_le_add (h2 ha) (d1 hb)
  · rintro _ ⟨a,b,ha,hb,rfl⟩
    exact add_le_add (h1 ha) (d1 hb)
  · rintro _ ⟨a,b,c,ha,hb,hc,rfl⟩
    exact add_le_add (add_le_add (h1 ha) (d1 hb))
      (div_le_div_of_nonneg_right (single_shifted F hi ht hu hc) (by positivity))

theorem joint_bddBelow (hs : VBound p.val s 0) (hd : VBound p.val (F.D s) d)
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) :
    BddBelow {a | J1 F s U a} ∧ BddBelow {a | J2 F s U a} ∧
    BddBelow {a | J21 F s U a} ∧ BddBelow {a | J22 F s U a} ∧
    BddBelow {a | J12 F s U a} ∧ BddBelow {a | J121 F s U a} := by
  obtain ⟨a,b,c,e,f,g⟩ := joint_lower F s hs hd ht hu
  exact ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩,⟨_,e⟩,⟨_,f⟩,⟨_,g⟩⟩

theorem inf_close {S T : Set ℝ} {x y : ℝ} (hs : S.Nonempty) (bs : BddBelow S)
    (ht : T.Nonempty) (bt : BddBelow T)
    (h1 : ∀ a ∈ S, ∃ b ∈ T, b ≤ a + 4*|x-y|)
    (h2 : ∀ b ∈ T, ∃ a ∈ S, a ≤ b + 4*|x-y|) :
    |sInf S - sInf T| ≤ 4*|x-y| := by
  have lo : sInf T - 4*|x-y| ≤ sInf S := by
    refine le_csInf hs (fun a ha => ?_)
    obtain ⟨b,hb,e⟩ := h1 a ha
    exact sub_le_iff_le_add.mpr ((csInf_le bt hb).trans e)
  have hi : sInf S - 4*|x-y| ≤ sInf T := by
    refine le_csInf ht (fun b hb => ?_)
    obtain ⟨a,ha,e⟩ := h2 b hb
    exact sub_le_iff_le_add.mpr ((csInf_le bs ha).trans e)
  rw [abs_le]
  constructor <;> linarith

end
end Global366
#print axioms Global366.axis_rep
#print axioms Global366.axis_kill
#print axioms Global366.axis_pair
#print axioms Global366.joint_witness
#print axioms Global366.joint_lower
#print axioms Global366.joint_bddBelow
#print axioms Global366.inf_close
