import PivotSame
import PivotCompare

/-! The finite identity on original integral columns at the actual
cutoff. For a fixed shift element, both totals are independent of
coefficient representatives, precision and denominator choices.
The statement does not use integration or change of coefficient ring. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Polynomial PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} (F : Fontaine p) (s : Fin 8 → ℂ_[p]) (Q : Fin 8 → Quad ℚ[X])

structure Model (d : ℕ) where
  x : Fin 8 → Lift93.B F
  V : Fin 8 → F.A
  T : Fin 8 → Quad F.A
  correct : ∀ i : Fin 8, SourceAt F i.val d (s i) (Q i) (x i) (V i) (T i)

variable {F s Q} {d e : ℕ}

def Model.baseCost (X : Model F s Q d) (U : F.A) (u : ℝ) :=
  originalBlocks (points F 8) (fontaineData p 8) (denominators F X.V U) 1
    (shifted F X.T U) 0 (L192 p u)

def Model.total (X : Model F s Q d) (U : F.A) (n : ℕ) (u : ℝ) :=
  originalBlocks (points F 8) (fontaineData p 8) (denominators F X.V U) n
    (shifted F X.T U) 0 (L192 p u) +
  originalTail (points F 8) (fontaineData p 8) (denominators F X.V U) n
    (shifted F X.T U) (levels p u) 0 (M192 p u n)

variable {q : ℚ} {U : F.A}

theorem Model.den_ne (X : Model F s Q d) (hU : RationalShift F q U) (i : Fin 8) :
    (points F 8 i).θ (denominators F X.V U i) ≠ 0 := by
  change F.atShift i.val (X.V i * U) ≠ 0
  rw [map_mul]
  exact mul_ne_zero (X.correct i).nonzero (hU.2 i.val).ne

theorem Model.formula (X : Model F s Q d) (hU : RationalShift F q U)
    (n : ℕ) (he : Even n) (u : ℝ) (hu : 1 ≤ u) :
    X.total U n u =
      Orders.J n * (X.baseCost U u - (fontaineData p 8).C (fun i => (levels p u i:ℝ))/2) +
        (n+1:ℝ)*(fontaineData p 8).C (fun i => (n:ℝ)*traceLevels p u i) := by
  have hc : Contacts (points F 8) (fontaineData p 8) := fun _ _ h => fontaine_contact F h
  apply direct_schedule (fontaineData p 8) (denominators F X.V U) (X.den_ne hU) hc
    n he (shifted F X.T U) _ _ _ (envelope p hu) (L192 p u) (M192 p u n)
    (visits_count _) (visits_count _)
  intro i
  have heq : (points F 8 i).θ (shifted F X.T U i).det =
      ((points F 8 i).θ (denominators F X.V U i))^2 := by
    change F.atShift i.val ((X.T i).scale (U^2)).det = (F.atShift i.val (X.V i * U))^2
    rw [Quad.det_scale,map_mul,map_pow,(X.correct i).residue,map_mul,mul_pow]
  rw [heq]
  simpa only [weight,ord,Nat.cast_ofNat] using (VExact.of_log (p:=p.val) (X.den_ne hU i)).pow 2

theorem Model.base_eq (X : Model F s Q d) (Y : Model F s Q e)
    (hU : RationalShift F q U) (u : ℝ) : X.baseCost U u = Y.baseCost U u := by
  have h : Agree (points F 8) (denominators F X.V U) (denominators F Y.V U)
      (shifted F X.T U) (shifted F Y.T U) := fun i v =>
    same_one F (X.correct i) (Y.correct i) U v
  apply Agree.blocks (fontaineData p 8) (X.den_ne hU) (Y.den_ne hU) h 0 (L192 p u)
  intro i
  rw [L192,visits_count,Pi.zero_apply,zero_add]
  unfold levels orderAt
  split_ifs <;> decide

theorem Model.total_eq (X : Model F s Q d) (Y : Model F s Q e)
    (hU : RationalShift F q U) (n : ℕ) (he : Even n) (u : ℝ) (hu : 1 ≤ u) :
    X.total U n u = Y.total U n u := by
  rw [X.formula hU n he u hu,Y.formula hU n he u hu,X.base_eq Y hU u]

theorem fixed_original (F : Fontaine p) (q : ℚ) (hq : 0 ≤ q) (s : Fin 8 → ℂ_[p])
    (hs : ∀ i, IsAlgebraic ℚ (s i)) (Q : Fin 8 → Quad ℚ[X])
    (hd : ∀ i, aeval (s i) (Q i).det = 1) :
    ∃ (U : F.A) (X : ∀ d, Model F s Q d), RationalShift F q U ∧
      ∀ (e : ℕ) (Y : Model F s Q e) (n : ℕ), Even n → ∀ u : ℝ, 1 ≤ u →
        Y.total U n u =
          Orders.J n * ((X 2).baseCost U u -
            (fontaineData p 8).C (fun i => (levels p u i:ℝ))/2) +
            (n+1:ℝ)*(fontaineData p 8).C (fun i => (n:ℝ)*traceLevels p u i) := by
  obtain ⟨U,x,V,T,hU,h,_,_⟩ := source_schedule F q hq s hs Q hd
  let X : ∀ d, Model F s Q d := fun d => ⟨x d,V d,T d,h d⟩
  refine ⟨U,X,hU,?_⟩
  intro e Y n he u hu
  rw [Y.formula hU n he u hu,Y.base_eq (X 2) hU u]

end
end Global366.SymStep
#print axioms Global366.SymStep.Model.formula
#print axioms Global366.SymStep.Model.base_eq
#print axioms Global366.SymStep.Model.total_eq
#check Global366.SymStep.fixed_original
#print axioms Global366.SymStep.fixed_original
