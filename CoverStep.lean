import SpectralW

/-! Only the 24 roots of the signed cover are needed for one pair.
An additive 1/600 in the estimate at each mark becomes 1/400 in
the arithmetic profile because the conversion factor is 2/mass. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {S : Finset Nat.Primes} {A : ℤ}

def CoverPoint (A : ℤ) (S : Finset Nat.Primes) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (e : E →ₐ[ℚ] ℂ) (Z u : E), Z^2+Z+1=0 → FullPoly (A:E) u = 0 →
    Nonreal e (1-u) (Z-Z^2*u) → Off S (1-u) (Z-Z^2*u) →
    ∀ T : Family E, admissible S (1-u) (Z-Z^2*u) T →
    gain S T ≤ mass * height S (1-u) (Z-Z^2*u) + (Asource + Profile366.contact)/2 + 1/600

/-- Pick actual fitted tests attaining at least the required prices.
The finite part of the height offsets the content of the chart. -/
theorem cover_prices {x y : E} {t : Gains E} (hi : On S x y t) :
    ∃ T : Family E, admissible S x y T ∧
      mass/2*combined S t + mass*finiteHeight S x y ≤ gain S T := by
  have hh (p : Nat.Primes) (v : PPlace E p.val) :
      ∃ u : Test p, p ∈ S → Fits u (atPlace p v x) (atPlace p v y) ∧
        mass/2*t p v *Real.log p.val + mass*logSize p v x y ≤ net u := by
    by_cases hp : p ∈ S
    · obtain ⟨u,hu,hb⟩ := pick_price (hi p hp v) (cells _)
      rw [norm_atPlace,norm_atPlace] at hb
      exact ⟨u,fun _ => ⟨hu,hb⟩⟩
    · exact ⟨⟨⟨1,0,0,1,by decide⟩,0,0,false⟩,fun h => False.elim (hp h)⟩
  choose T hT using hh
  refine ⟨T,fun p hp v => (hT p v hp).1,?_⟩
  unfold combined finiteHeight gain
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro v _
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left (hT p v hp).2 (Place.weight_pos v.place).le)

/-- Average the 24 individual estimates without assuming the roots
are distinct. All embeddings are taken in one common Galois field. -/
theorem cover_average (q : CoverPoint A S) (R : Idx → ℂ)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i))
    (ζ : ℂ) (hζ : ζ^2+ζ+1=0) (hn : ∀ i, notReal ζ (R i))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside Idx (coverPoly A) p) :
    mass/2 * (∑ p ∈ S, g p * Real.log p.val) - Profile366.contact/2 ≤
      mass/2*((∑ i, Real.log (archSq ζ (R i))) / 24) +
        (Spectral93.C+Spectral93.Dplus)/2 + 1/600 := by
  obtain ⟨K,f,k,G,e,Z,U,rfl,hU⟩ := commonNumberField (coverPoly A) R hR ζ hζ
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
    have hg := q K e Z _ hz (root i) hnr ho T hT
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

theorem cover_step {a b : ℕ} (ha : 36 ≤ a) (h : Neighbours a b)
    (q : CoverPoint (orient a b) ((primes a b).subtype Nat.Prime)) :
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
  have bound := cover_average (S:=S) q R he hexRoot (zeta_eq u.1 u.2) hN (fun p => g p.val) hin hout
  have hsum : (∑ p ∈ S, g p.val * Real.log p.val) = localSum a b (usePlan a) :=
    Finset.sum_subtype_of_mem (fun r => g r * Real.log r) (fun _ hp => prime_mem hp)
  rw [hsum,hH,mark_height _ _ _ u.1 u.2] at bound
  unfold excess mass
  unfold mass at bound
  linarith only [bound]

end
end Global366
#print Global366.CoverPoint
#check Global366.cover_step
#print axioms Global366.cover_prices
#print axioms Global366.cover_average
#print axioms Global366.cover_step
