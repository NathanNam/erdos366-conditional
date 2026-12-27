import JointGains

/-! Transferring all the columns of an ordered list of readings between
two shifts. In either direction the *restored* outputs are multiplied
by the same dual number at a fixed slot. This preserves the earlier
kernels and increases each reading by exactly its share of the shift. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {p : Nat.Primes} (F : Fontaine p)

def CanShift (J : F.A → ℝ → Prop) : Prop :=
  ∀ {x y a : ℝ} {U V : F.A}, U ∈ F.T → V ∈ F.T →
    VExact p.val (F.atShift 0 U) (x/2) → VExact p.val (F.atShift 0 V) (y/2) →
    J U a → ∃ b, J V b ∧ b ≤ a + 4*|x-y|

structure Rescale (s : ℂ_[p]) (U V : F.A) (d : ℝ) where
  col : Col F → Col F
  factor : ℕ → DualNumber ℂ_[p]
  depth : ∀ j, VExact p.val (fst (factor j)) ((p.val:ℝ)^j*d)
  src : ∀ j, F.atShift j U ≠ 0
  dst : ∀ j, F.atShift j V ≠ 0
  rep : ∀ j X z, Represents F j U s X z →
    Represents F j V s (col X) (factor j*z)

variable {x y a d : ℝ} {U V : F.A} {s : ℂ_[p]}

theorem quotient_depth (ht : U ∈ F.T) (ht' : V ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hv : VExact p.val (F.atShift 0 V) (y/2)) (hle : x ≤ y) :
    ∃ T : F.A, V=U*T ∧
      ∀ j, VExact p.val (fst (F.dual (F.frob j T))) ((p.val:ℝ)^j*(|x-y|/2)) := by
  have hn : ‖F.atShift 0 V‖ ≤ ‖F.atShift 0 U‖ := by
    rw [hu]
    exact hv.bound.mono (by linarith)
  obtain ⟨T,hT⟩ := divides F 0 ht ht' hn
  refine ⟨T,hT,fun j => ?_⟩
  have hj := (shifted_depth F ht' hv j).div (shifted_depth F ht hu j)
  rw [hT,map_mul,mul_div_cancel_left₀ _ (shifted_depth F ht hu j).ne] at hj
  rw [F.fst_dual,← Fontaine.atShift_apply,abs_of_nonpos (sub_nonpos.mpr hle)]
  convert hj using 1
  ring

/-- If V = U·T, the forward map multiplies the second coordinate by
T². If U = V·T, the reverse map multiplies the first coordinate by T². -/
theorem rescale_exists (s : ℂ_[p]) (ht : U ∈ F.T) (ht' : V ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hv : VExact p.val (F.atShift 0 V) (y/2)) :
    Nonempty (Rescale F s U V (|x-y|/2)) := by
  have su (j : ℕ) := (shifted_depth F ht hu j).ne
  have sv (j : ℕ) := (shifted_depth F ht' hv j).ne
  rcases le_total x y with h|h
  · obtain ⟨T,hT,hvT⟩ := quotient_depth F ht ht' hu hv h
    refine ⟨⟨fun X => (X.1,T^2*X.2),fun j => F.dual (F.frob j T),hvT,su,sv,?_⟩⟩
    intro j X z hz
    rw [hT]
    simp only [Represents,value,map_mul,map_pow] at hz ⊢
    linear_combination (F.dual (F.frob j T))^2 * hz
  · obtain ⟨T,hT,hvT⟩ := quotient_depth F ht' ht hv hu h
    rw [abs_sub_comm y x] at hvT
    refine ⟨⟨fun X => (T^2*X.1,X.2),fun j => F.dual (F.frob j T),hvT,su,sv,?_⟩⟩
    intro j X z hz
    rw [hT] at hz
    simp only [Represents,value,map_mul,map_pow] at hz ⊢
    linear_combination hz

namespace Rescale
variable {F} (M : Rescale F s U V d)
variable {j : ℕ} {H H' : Col F → Prop} {X : Col F}

theorem k1 (h : K1 F s U j X) : K1 F s V j (M.col X) := by
  obtain ⟨z,hz⟩ := exists_rep F j (M.src j) s X
  rw [K1_iff F (M.dst j) (M.rep j X z hz),fst_mul,(K1_iff F (M.src j) hz).mp h,mul_zero]

theorem k2 (h : K2 F s U j X) : K2 F s V j (M.col X) := by
  obtain ⟨z,hz⟩ := exists_rep F j (M.src j) s X
  rw [K2_iff F (M.dst j) (M.rep j X z hz),(K2_iff F (M.src j) hz).mp h,mul_zero]

theorem single (hk : ∀ X, H X → H' (M.col X)) (ha : JSingle F s U j H a) :
    JSingle F s V j H' (a+(p.val:ℝ)^j*d) := by
  obtain ⟨X,z,hx,hz,h⟩ := ha
  refine ⟨_,_,hk X hx,M.rep j X z hz,?_⟩
  rw [fst_mul,add_comm]
  exact (M.depth j).mul h

theorem double (hk : ∀ X, H X → H' (M.col X)) (ha : JDouble F s U j H a) :
    JDouble F s V j H' (a+2*((p.val:ℝ)^j*d)) := by
  obtain ⟨X,Y,z,y,hx,hy,hz,hy',h0,h⟩ := ha
  refine ⟨_,_,_,_,hk X hx,hk Y hy,M.rep j X z hz,M.rep j Y y hy',?_,?_⟩
  · rw [fst_mul,h0,mul_zero]
  · rw [fst_mul,DualNumber.snd_mul,h0,mul_zero,add_zero]
    have g := h.mul ((M.depth j).pow 2)
    simp only [Nat.cast_ofNat] at g
    convert g using 1
    ring

end Rescale

namespace Rescale
variable {F} (M : Rescale F s U V d)
include M

theorem move1 (ha : J1 F s U a) : J1 F s V (a+d) := by
  have h := M.single (H':=fun _ => True) (fun _ _ => trivial) ha
  simpa only [J1,pow_zero,one_mul] using h

theorem move2 (ha : J2 F s U a) : J2 F s V (a+2*d) := by
  have h := M.double (H':=fun _ => True) (fun _ _ => trivial) ha
  simpa only [J2,pow_zero,one_mul] using h

theorem move21 (ha : J21 F s U a) : J21 F s V (a+3*d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  refine ⟨_,_,M.move2 hu,M.single (fun _ h => M.k2 h) hv,?_⟩
  have hn : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [pow_one]
  field_simp
  ring

theorem move12 (ha : J12 F s U a) : J12 F s V (a+3*d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  refine ⟨_,_,M.move1 hu,M.double (fun _ h => M.k1 h) hv,?_⟩
  have hn : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [pow_one]
  field_simp
  ring

theorem move22 (ha : J22 F s U a) : J22 F s V (a+4*d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ha
  refine ⟨_,_,M.move2 hu,M.double (fun _ h => M.k2 h) hv,?_⟩
  have hn : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [pow_one]
  field_simp
  ring

theorem move121 (ha : J121 F s U a) : J121 F s V (a+4*d) := by
  obtain ⟨u,v,b,hu,hv,hb,rfl⟩ := ha
  refine ⟨_,_,_,M.move1 hu,M.double (fun _ h => M.k1 h) hv,
    M.single (fun _ h => ⟨M.k1 h.1,M.k2 h.2⟩) hb,?_⟩
  have hn : (p.val:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  rw [pow_one]
  field_simp
  ring

end Rescale

/-- The exact change is d for each reading, where d = |x-y|/2. -/
theorem shift_exact (s : ℂ_[p]) (ht : U ∈ F.T) (ht' : V ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hv : VExact p.val (F.atShift 0 V) (y/2)) :
    let d := |x-y|/2
    (∀ {a}, J1 F s U a → J1 F s V (a+d)) ∧
    (∀ {a}, J2 F s U a → J2 F s V (a+2*d)) ∧
    (∀ {a}, J21 F s U a → J21 F s V (a+3*d)) ∧
    (∀ {a}, J12 F s U a → J12 F s V (a+3*d)) ∧
    (∀ {a}, J22 F s U a → J22 F s V (a+4*d)) ∧
    (∀ {a}, J121 F s U a → J121 F s V (a+4*d)) := by
  obtain ⟨M⟩ := rescale_exists F s ht ht' hu hv
  exact ⟨M.move1,M.move2,M.move21,M.move12,M.move22,M.move121⟩

theorem shift1 (s : ℂ_[p]) : CanShift F (J1 F s) := by
  intro x y a U V ht ht' hu hv ha
  exact ⟨_,(shift_exact F s ht ht' hu hv).1 ha,by linarith [abs_nonneg (x-y)]⟩

theorem shift2 (s : ℂ_[p]) : CanShift F (J2 F s) := by
  intro x y a U V ht ht' hu hv ha
  exact ⟨_,(shift_exact F s ht ht' hu hv).2.1 ha,by linarith [abs_nonneg (x-y)]⟩

theorem shift21 (s : ℂ_[p]) : CanShift F (J21 F s) := by
  intro x y a U V ht ht' hu hv ha
  exact ⟨_,(shift_exact F s ht ht' hu hv).2.2.1 ha,by linarith [abs_nonneg (x-y)]⟩

theorem shift12 (s : ℂ_[p]) : CanShift F (J12 F s) := by
  intro x y a U V ht ht' hu hv ha
  exact ⟨_,(shift_exact F s ht ht' hu hv).2.2.2.1 ha,by linarith [abs_nonneg (x-y)]⟩

theorem shift22 (s : ℂ_[p]) : CanShift F (J22 F s) := by
  intro x y a U V ht ht' hu hv ha
  exact ⟨_,(shift_exact F s ht ht' hu hv).2.2.2.2.1 ha,by linarith [abs_nonneg (x-y)]⟩

theorem shift121 (s : ℂ_[p]) : CanShift F (J121 F s) := by
  intro x y a U V ht ht' hu hv ha
  exact ⟨_,(shift_exact F s ht ht' hu hv).2.2.2.2.2 ha,by linarith [abs_nonneg (x-y)]⟩

end
end Global366
#print axioms Global366.shift_exact
#print axioms Global366.shift1
#print axioms Global366.shift2
#print axioms Global366.shift21
#print axioms Global366.shift12
#print axioms Global366.shift22
#print axioms Global366.shift121
