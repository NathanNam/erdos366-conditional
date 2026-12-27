import RealApplication

/-! Identify the first two normalized row readings with the two components of
the reciprocal dual number. Degree one orders the coefficients as (Y,X).
Division by the Fontaine parameter on the residue kernel introduces a minus
sign, because its shifted dual has second component -1. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open SymStep Change RealLocal Polynomial Finset TrivSqZeroExt SlotLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]}
  {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ} {U : F.A}

/-- The full dual relation is already contained in the first conjunct of
the lift's preservation property, independently of the precision parameter. -/
theorem dual_entry {j : ℕ} {z : ℂ_[p]} {x : Lift93.B F} {P : ℚ[X]} {V T : F.A}
    (hx : Lift93.loc F j x = inl z)
    (he : Lift93.incl F T = aeval x P * Lift93.incl F V) :
    Lift93.shifted F j T = inl (aeval z P) * Lift93.shifted F j V := by
  rw [← Lift93.loc_incl,he,map_mul,loc_polynomial F j hx,Lift93.loc_incl]

theorem degree_one_dot (X : Model F s Q d) (i : Fin 8) (hU : RationalShift F q U)
    (Y : Fin 2 → F.A) :
    dot ((modelRows X hU 1).row (i,1)) Y =
      (X.T i).a * (U^2 * Y 1) + (X.T i).b * Y 0 := by
  change (∑ j : Fin 2, powers 1 (shifted F X.T U) i 1 j * Y j) = _
  rw [Fin.sum_univ_two,powers,(first_row_orientation _).2,(first_row_orientation _).1]
  change (X.T i).b * Y 0 + ((X.T i).a * U^2) * Y 1 = _
  rw [mul_assoc,add_comm]

theorem degree_one_den (X : Model F s Q d) (i : Fin 8) (hU : RationalShift F q U) :
    (modelRows X hU 1).den (i,1) = X.V i * U := by
  change (X.V i * U)^1 = _
  exact pow_one _

theorem dual_dot (X : Model F s Q d) (i : Fin 8) (hU : RationalShift F q U)
    {z a : ℂ_[p]} (ha1 : aeval (s i) (Q i).a = a) (hb1 : aeval (s i) (Q i).b = a*z)
    (Y : Fin 2 → F.A) {y : DualNumber ℂ_[p]}
    (hy : Read366.Represents F i.val U z (Y 1,Y 0) y) :
    Lift93.shifted F i.val (dot ((modelRows X hU 1).row (i,1)) Y) =
      Lift93.shifted F i.val ((modelRows X hU 1).den (i,1)) * inl a * y := by
  have hc := X.correct i
  have e : Lift93.shifted F i.val U * y =
      Lift93.shifted F i.val (U^2 * Y 1) + inl z * Lift93.shifted F i.val (Y 0) := hy
  rw [degree_one_dot,degree_one_den,map_add,map_mul _ (X.T i).a,map_mul _ (X.T i).b,
    dual_entry hc.preserves.1 hc.cleared.1,dual_entry hc.preserves.1 hc.cleared.2.1,
    ha1,hb1,inl_mul,map_mul _ (X.V i)]
  calc
    _ = Lift93.shifted F i.val (X.V i) * inl a *
        (Lift93.shifted F i.val (U^2 * Y 1) + inl z * Lift93.shifted F i.val (Y 0)) := by ring
    _ = _ := by rw [← e]; ring

theorem row_readings {ι : Type} {m : ℕ} (B : Rows F ι m) (r : ι) (Y : Fin m → F.A)
    {a : ℂ_[p]} (ha : a ≠ 0) {y : DualNumber ℂ_[p]}
    (he : Lift93.shifted F (B.slot r) (dot (B.row r) Y) =
      Lift93.shifted F (B.slot r) (B.den r) * inl a * y) :
    B.read r 0 Y / a = fst y ∧ (fst y = 0 → B.read r 1 Y / a = -snd y) := by
  have he₁ := congrArg fst he
  simp only [fst_mul,fst_inl,Lift93.first] at he₁
  constructor
  · have h0 : dot (B.row r) Y = (B.pt r).ξ ^ 0 * dot (B.row r) Y := by rw [pow_zero,one_mul]
    rw [B.read_at h0,div_eq_iff ha,div_eq_iff (B.hn r),he₁]
    ring
  · intro hy
    have hk : F.atShift (B.slot r) (dot (B.row r) Y) = 0 := by rw [he₁,hy,mul_zero]
    obtain ⟨W,hW⟩ := F.dvd_of_atShift hk
    have h1 : dot (B.row r) Y = (B.pt r).ξ ^ 1 * W := by rw [pow_one]; exact hW
    rw [hW,map_mul] at he
    have he₂ := congrArg snd he
    simp only [DualNumber.snd_mul,Lift93.first,Lift93.second_xi,F.atShift_ξ,fst_mul,
      fst_inl,hy,mul_zero,zero_mul,zero_add,add_zero,neg_one_mul] at he₂
    rw [B.read_at h1,div_eq_iff ha,div_eq_iff (B.hn r)]
    linear_combination -he₂

theorem dual_read (X : Model F s Q d) (i : Fin 8) (hU : RationalShift F q U)
    {z a : ℂ_[p]} (hz : ‖z‖ ≤ 1) (ha : a ≠ 0)
    (ha1 : aeval (s i) (Q i).a = a) (hb1 : aeval (s i) (Q i).b = a*z)
    (Y : Fin 2 → F.A) :
    ∃ y : DualNumber ℂ_[p], Read366.Represents F i.val U z (Y 1,Y 0) y ∧
      (modelRows X hU 1).read (i,1) 0 Y / coordinate X i = fst y ∧
      (fst y = 0 → (modelRows X hU 1).read (i,1) 1 Y / coordinate X i = -snd y) := by
  have hle : ‖a*z‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have hc : coordinate X i = a := by
    rw [coordinate,ha1,hb1,ite_eq_left hle]
  obtain ⟨y,hy⟩ := Read366.exists_rep F i.val (hU.2 i.val).ne z (Y 1,Y 0)
  rw [hc]
  exact ⟨y,hy,row_readings (modelRows X hU 1) (i,1) Y ha (dual_dot X i hU ha1 hb1 Y hy)⟩

end
end Global366.GainLink
#print axioms Global366.GainLink.dual_entry
#print axioms Global366.GainLink.degree_one_dot
#print axioms Global366.GainLink.degree_one_den
#print axioms Global366.GainLink.dual_dot
#print axioms Global366.GainLink.row_readings
#check Global366.GainLink.dual_read
#print axioms Global366.GainLink.dual_read
