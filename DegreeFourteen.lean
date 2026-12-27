import DegreeConjugate
import DegreeHeight
import CoverStepField

/-! In the original orientation the average archimedean cost gives the
cost of each individual mark. The second argument 0 of arch fixes the
negative sign and has no other role. -/
namespace Global366
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Finset Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 510
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {Z u : E} {a : ℕ}

theorem exact_cover_arch (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ)
    (hK : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    archMean (1-u) (Z-Z^2*u) = arch a 0 / 2 := by
  let A : ℤ := -(a:ℤ)
  have hA : A ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  have hsg : Profile366.signed a 0 = 64*(A:ℂ) := by simp [Profile366.signed,A]
  have hx := hexRoot_coords
  obtain ⟨R,hR,_,hH⟩ := complexFamily a 0 A hsg hexRoot
    (fun _ h _ hg => all_nonreal (by omega) h hg hx.1 hx.2)
  have he (z : ℂ) : Read366.evalInt z (coverPoly A) = ∏ i, (z-R i) := by
    rw [evalCover,hR]
  have hn : coverQ A ≠ 0 := by
    unfold coverQ
    refine mul_ne_zero (mappedPoly_ne _ R he) ?_
    intro h
    have h0 := congrArg (eval (0:ℚ)) h
    norm_num at h0
  have lift (i : Idx) : ∃ y : E, e y = R i := by
    change R i ∈ e.range
    have hs : IsSplittingField ℚ E (coverQ A) := hK
    rw [← IsSplittingField.adjoin_rootSet_eq_range E (coverQ A) e]
    refine Algebra.subset_adjoin (mem_rootSet.mpr ⟨hn,?_⟩)
    have h : aeval (R i) (coverPoly A) = 0 := by
      change Read366.evalInt (R i) (coverPoly A) = 0
      rw [he]
      exact prod_eq_zero (mem_univ i) (sub_self _)
    simp only [coverQ,map_mul,aeval_map_algebraMap,h,zero_mul]
  choose U hU using lift
  have hroot (i : Idx) : FullPoly (A:E) (U i) = 0 := by
    have h := hR (R i)
    rw [prod_eq_zero (mem_univ i) (sub_self _)] at h
    exact e.injective (by simpa [FullPoly,map_ofNat,hU] using h)
  have hZ : (e Z)^2+e Z+1=0 := by simpa using congrArg e hz
  have eq := arch_sum e (coverPoly A) U (fun z => by simpa only [hU] using he z) Z hz
  have hs (i : Idx) : archMean (1-U i) (Z-Z^2*U i) = archMean (1-u) (Z-Z^2*u) :=
    common_arch hA hu (hroot i) hz hz
  simp_rw [hs,hU,sameHex hZ (zeta_eq hx.1 hx.2)] at eq
  rw [sum_const,card_univ,cardIdx,nsmul_eq_mul] at eq
  rw [mark_height _ _ _ hx.1 hx.2] at hH
  push_cast at eq
  linarith only [eq,hH]

theorem cover_height_fourteen (ha : 2^60 ≤ a) (hb : a ≤ 2^456)
    (e : E →ₐ[ℚ] ℂ) (hK : InCoverField (-(a:ℤ)) E) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    projective (1-u) (Z-Z^2*u) ≤ 14 := by
  unfold projective
  refine add_le_of_le_of_nonpos ?_ (tsum_nonpos (cover_finite hz hu))
  rw [exact_cover_arch ha e hK hz hu]
  have hl := Real.log_le_log (by exact_mod_cast (show 0<a by omega) : (0:ℝ) < a)
    (by exact_mod_cast hb : (a:ℝ) ≤ 2^456)
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith only [arch_upper (b:=0) ha,hl,Real.log_two_lt_d9,Spectral93.log_three.2]

end
end Global366
#print axioms Global366.exact_cover_arch
#print axioms Global366.cover_height_fourteen
