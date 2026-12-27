import CoverStep

/-! Restrict the cover calculation to its own splitting field.
The field is unique up to ℚ-isomorphism, even when the
degree-24 polynomial is reducible or has repeated roots. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {S : Finset Nat.Primes} {A : ℤ}

open Polynomial in
def coverQ (A : ℤ) : Polynomial ℚ :=
  (coverPoly A).map (algebraMap ℤ ℚ) * (X^2+X+1)

def InCoverField (A : ℤ) (E : Type) [Field E] [NumberField E] : Prop :=
  Polynomial.IsSplittingField ℚ E (coverQ A)

def CoverFieldPoint (A : ℤ) (S : Finset Nat.Primes) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (Z u : E),
    InCoverField A E → Z^2+Z+1=0 → FullPoly (A:E) u = 0 →
    Nonreal e (1-u) (Z-Z^2*u) → Off S (1-u) (Z-Z^2*u) →
    ∀ T : Family E, admissible S (1-u) (Z-Z^2*u) T →
    gain S T ≤ mass * height S (1-u) (Z-Z^2*u) + (Asource + Profile366.contact)/2 + 1/600

open Polynomial in
theorem cover_numberField (A : ℤ) (R : Idx → ℂ)
    (hR : ∀ z, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) (ζ : ℂ) (hζ : ζ^2+ζ+1=0) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (_ : IsGalois ℚ E) (e : E →ₐ[ℚ] ℂ) (Z : E) (U : Idx → E),
      InCoverField A E ∧ e Z = ζ ∧ ∀ i, e (U i) = R i := by
  classical
  let P := coverPoly A
  let Q := coverQ A
  have hn : Q ≠ 0 := by
    unfold Q coverQ
    refine mul_ne_zero (mappedPoly_ne P R hR) ?_
    intro h
    have h0 := congrArg (eval (0:ℚ)) h
    norm_num at h0
  let E := Q.SplittingField
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  let e : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hG : IsGalois ℚ E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  have lift (x : ℂ) (h : aeval x Q = 0) : ∃ y : E, e y = x := by
    change x ∈ e.range
    rw [← IsSplittingField.adjoin_rootSet_eq_range E Q e]
    exact Algebra.subset_adjoin (mem_rootSet.mpr ⟨hn,h⟩)
  obtain ⟨Z,hZ⟩ := lift ζ (by simp [Q,coverQ,hζ])
  have isRoot (i : Idx) : aeval (R i) Q = 0 := by
    have h : aeval (R i) (coverPoly A) = 0 := by
      change Read366.evalInt (R i) P = 0
      rw [hR]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [Q,coverQ,map_mul,aeval_map_algebraMap,h,zero_mul]
  choose U hU using fun i => lift _ (isRoot i)
  exact ⟨E,inferInstance,inferInstance,hG,e,Z,U,show IsSplittingField ℚ E Q from inferInstance,hZ,hU⟩

/-- Average the 24 individual estimates without assuming the roots
are distinct. All embeddings are taken in one common Galois field. -/
theorem cover_average_field (q : CoverFieldPoint A S) (R : Idx → ℂ)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i))
    (ζ : ℂ) (hζ : ζ^2+ζ+1=0) (hn : ∀ i, notReal ζ (R i))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside Idx (coverPoly A) p) :
    mass/2 * (∑ p ∈ S, g p * Real.log p.val) - Profile366.contact/2 ≤
      mass/2*((∑ i, Real.log (archSq ζ (R i))) / 24) +
        (Spectral93.C+Spectral93.Dplus)/2 + 1/600 := by
  obtain ⟨K,f,k,G,e,Z,U,hK,rfl,hU⟩ := cover_numberField A R hR ζ hζ
  have he : R = fun i => e (U i) := funext fun i => (hU i).symm
  subst R
  have hz : Z^2+Z+1=0 := e.injective (by simpa using hζ)
  have root (i : Idx) : FullPoly (A:K) (U i) = 0 := by
    have h := hR (e (U i))
    rw [evalCover,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at h
    exact e.injective (by simpa [FullPoly,map_ofNat] using h)
  have hh (p : Nat.Primes) (v : PPlace K p.val) :
      ∃ t : Idx → ℝ, p ∈ S →
        (∀ i, Local p (atPlace p v (1-U i)) (atPlace p v (Z-Z^2*U i)) (t i)) ∧
        (Fintype.card Idx:ℝ)*g p ≤ ∑ i, t i := by
    by_cases hp : p ∈ S
    · obtain ⟨t,ht⟩ := local_list e _ U hR Z hz p v (hin p hp)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fun _ => 0,fun h => False.elim (hp h)⟩
  choose u hu using hh
  let t : Idx → Gains K := fun i p v => u p v i
  let L := fun i => archMean (1-U i) (Z-Z^2*U i) + 1/800
  have h (i : Idx) : mass/2 * combined S (t i) - Profile366.contact/2 ≤
      mass * L i + (Spectral93.C+Spectral93.Dplus)/2 := by
    have hnr : Nonreal e (1-U i) (Z-Z^2*U i) := by simpa [Nonreal,notReal] using hn i
    have ho : Off S (1-U i) (Z-Z^2*U i) :=
      fun p hp v => off_list e _ U hR Z hz p v (hout p hp) i
    have hi : On S (1-U i) (Z-Z^2*U i) (t i) := fun p hp v => (hu p v hp).1 i
    obtain ⟨T,hT,hb⟩ := cover_prices hi
    have hg := q K e Z _ hK hz (root i) hnr ho T hT
    rw [Asource_eq,height] at hg
    dsimp only [L]
    unfold mass at hg hb ⊢
    linarith only [hg,hb]
  have hv := average_ineq (S:=S) (b:=g) t L (fun p hp v => (hu p v hp).2) h
  dsimp only [L] at hv
  rw [sum_add_distrib,arch_sum e _ U hR Z hz,sum_const,card_univ,cardIdx,nsmul_eq_mul,
    show ((24:ℕ):ℝ)=24 by norm_num] at hv
  unfold mass at hv ⊢
  linarith only [hv]

theorem cover_step_field {a b : ℕ} (ha : 36 ≤ a) (h : Neighbours a b)
    (q : CoverFieldPoint (orient a b) ((primes a b).subtype Nat.Prime)) :
    Profile366.excess a b ≤ 1/400 := by
  obtain ⟨ap,bp,h3,h2,adj⟩ := h
  have u := hexRoot_coords
  have hA : Profile366.signed a b = 64*((orient a b : ℤ):ℂ) := by
    unfold Profile366.signed orient
    split <;> simp
  obtain ⟨R,hR,hN,hH⟩ := complexFamily a b _ hA hexRoot
    (fun _ z _ hU => all_nonreal ha z hU u.1 u.2)
  have he (z : ℂ) : Read366.evalInt z (coverPoly (orient a b)) = ∏ i, (z-R i) := by
    rw [evalCover,hR]
  let S : Finset Nat.Primes := (primes a b).subtype Nat.Prime
  have mem (p : Nat.Primes) : p ∈ S ↔ p.val ∈ primes a b := Finset.mem_subtype
  let g := fun p => Profile366.score p (a.factorization p) (b.factorization p) (usePlan a p)
  have hin (p : Nat.Primes) (_hp : p ∈ S) : Inside Idx (coverPoly (orient a b)) p (g p.val) := by
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    exact inside (regular atTwoComplete atThreeComplete
      (gap ap h3 _ p.prop) (gap bp h2 _ p.prop) h1 h2' _)
  have hout (p : Nat.Primes) (hp : p ∉ S) : Outside Idx (coverPoly (orient a b)) p := by
    have hx := mt (mem p).mpr hp
    simp only [primes,mem_insert,mem_union,not_or] at hx
    have pp := p.prop.two_le
    have z {r : ℕ} (hr : 0<r) (hf : p.val ∉ r.primeFactors) : r.factorization p.val=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun hh => hf (Nat.mem_primeFactors.mpr ⟨p.prop,hh,hr.ne'⟩))
    obtain ⟨h1,h2'⟩ := orientation p ap bp adj
    rw [z ap hx.2.2.1,Nat.cast_zero] at h1
    rw [z bp hx.2.2.2,Nat.cast_zero] at h2'
    exact unweighted (by omega) h1 h2' rfl
  have bound := cover_average_field (S:=S) q R he hexRoot (zeta_eq u.1 u.2) hN (fun p => g p.val) hin hout
  have hsum : (∑ p ∈ S, g p.val * Real.log p.val) = localSum a b (usePlan a) :=
    Finset.sum_subtype_of_mem (fun r => g r * Real.log r) (fun _ hp => prime_mem hp)
  rw [hsum,hH,mark_height _ _ _ u.1 u.2] at bound
  unfold excess mass
  unfold mass at bound
  linarith only [bound]

end
end Global366
#print Global366.CoverFieldPoint
#check Global366.cover_step_field
#print axioms Global366.cover_numberField
#print axioms Global366.cover_average_field
#print axioms Global366.cover_step_field
