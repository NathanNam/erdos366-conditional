import ChangeContact

/-! The two local identities for common rows, with all infima taken
on the starting lattices. The same schedules work for every choice of
cleared arithmetic constants. No integration is involved. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

open NumberField Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {σ : Fin e ≃ Fontaine.Branch p K}
variable {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]} {d : ℕ} {q : ℚ} {U : F.A}
variable (R : Constants K σ s Q) (X : Model F s Q d) (hU : RationalShift F q U)

structure Compared (n : ℕ) (u : ℝ) (L : List (Fin 8 × Fin (1+1)))
    (M : List (Fin 8 × Fin (n+1))) : Prop where
  lowCount : ∀ r, L.count r = baseOrders p u r
  highCount : ∀ r, M.count r = profile p u n r
  lowAttain : (R.extRows X hU 1).Attained 0 L
  highAttain : (R.extRows X hU n).Attained 0 M
  lowSplit : (R.extRows X hU 1).Split (baseOrders p u)
  highSplit : (R.extRows X hU n).Split (profile p u n)
  base : (modelRows X hU 1).cost 0 L = X.baseCost U u
  power : (modelRows X hU n).cost 0 M = X.total U n u
  changeBase : (R.extRows X hU 1).cost 0 L = (e:ℝ)*X.baseCost U u +
    ord p (discr K : ℂ_[p])/2 * mass p (low p u)
  changePower : (R.extRows X hU n).cost 0 M = (e:ℝ)*X.total U n u +
    ord p (discr K : ℂ_[p])/2 * squares p u n
  symmetric : (R.extRows X hU n).cost 0 M =
    Orders.J n * ((R.extRows X hU 1).cost 0 L - branchContact F K σ (low p u)/2) +
      (n+1:ℝ) * branchContact F K σ (high p u n)

theorem combine (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K) {n : ℕ} (he : Even n)
    (hd : max 2 (3*n) ≤ d) {u : ℝ} (hu : 1 ≤ u) :
    ∃ (L : List (Fin 8 × Fin (1+1))) (M : List (Fin 8 × Fin (n+1))),
      ∀ R : Constants K σ s Q, Compared R X hU n u L M := by
  obtain ⟨L,hl,ha⟩ := base_schedule X hU u
  obtain ⟨M,hm,hb⟩ := same_schedule X hU n u
  refine ⟨L,M,fun R => ?_⟩
  obtain ⟨h1,h2,hlow⟩ := base_comparison R X hU (le_trans (le_max_left _ _) hd) u L hl
  obtain ⟨h3,h4,hhigh⟩ := R.comparison X hU he (le_trans (le_max_right _ _) hd) hu M hm
  rw [ha] at hlow
  rw [hb] at hhigh
  refine ⟨hl,hm,h1,h3,h2,h4,ha,hb,hlow,hhigh,?_⟩
  rw [hlow,hhigh,contact_change,contact_change,square_mass,X.formula hU n he u hu]
  unfold low high
  ring

theorem defined_algebraic (h : DefinedOver K s) (i : Fin 8) : IsAlgebraic ℚ (s i) := by
  obtain ⟨τ,y,hy⟩ := h i
  rw [← hy,← RingHom.toRatAlgHom_apply]
  exact ((Algebra.IsIntegral.isIntegral (R:=ℚ) y).map τ.toRatAlgHom).isAlgebraic

/-- No coefficient lifts, branch representatives, schedules, pivot
histories, or comparison identities are required as input. -/
theorem fixed_w9_w10 (F : Fontaine p) (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : Fin e ≃ Fontaine.Branch p K)
    (s : Fin 8 → ℂ_[p]) (hs : DefinedOver K s) (Q : Fin 8 → Quad ℚ[X])
    (hdet : ∀ i, aeval (s i) (Q i).det = 1) (q : ℚ) (hq : 0 ≤ q) :
    Nonempty (Constants K σ s Q) ∧
    ∃ (U : F.A) (hU : RationalShift F q U) (X : ∀ d, Model F s Q d),
      ∀ (n : ℕ), Even n → ∀ u : ℝ, 1 ≤ u →
        ∃ (L : List (Fin 8 × Fin (1+1))) (M : List (Fin 8 × Fin (n+1))),
          ∀ R : Constants K σ s Q, Compared R (X (max 2 (3*n))) hU n u L M := by
  obtain ⟨U,X,hU,_⟩ := fixed_original F q hq s (defined_algebraic hs) Q hdet
  exact ⟨constants_exist K σ s Q hs,U,hU,X,fun n he u hu =>
    combine (X _) hU K σ he le_rfl hu⟩

end
end Global366.Change

#print axioms Global366.Change.combine
#check Global366.Change.fixed_w9_w10
#print axioms Global366.Change.fixed_w9_w10
