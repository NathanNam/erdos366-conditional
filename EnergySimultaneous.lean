import EnergyDirect

/-! Build all local tests over a common field of definition of the
presentations. This avoids transporting individual fitted Witt tests.
A separate packet is allowed for each mark. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Weighted93
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {S : Finset Nat.Primes} {A : ℤ}

/-- An open existence statement. Each of the 24 marks can have its own
degree, packet rows and profile mesh, over one extension. -/
def SimultaneousPackets : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F], Imaginary F →
    ∀ x y : Idx → F, (∀ i, Nonrational (x i) (y i)) →
      ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E)
        (_ : Algebra F E) (_ : IsScalarTower ℚ F E),
          ∀ i, HasPacket (incl F E (x i)) (incl F E (y i))

/-- A weaker requirement limited to the roots of the cover. -/
def CoverPackets (A : ℤ) : Prop :=
  ∀ (R : Idx → ℂ), (∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i)) →
    ∀ (ζ : ℂ), ζ^2+ζ+1=0 → (∀ i, notReal ζ (R i)) →
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
        (e : K →ₐ[ℚ] ℂ) (Z : K) (U : Idx → K),
          e Z = ζ ∧ (∀ i, e (U i) = R i) ∧
            ∀ i, HasPacket (1-U i) (Z-Z^2*U i)

theorem extend_complex {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    [Algebra F E] [IsScalarTower ℚ F E] (σ : F →ₐ[ℚ] ℂ) :
    ∃ τ : E →ₐ[ℚ] ℂ, ∀ a, τ (incl F E a) = σ a := by
  let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨g,hg⟩ := (towerLabels (τ.comp (incl F E))).surjective σ
  refine ⟨τ.comp (g.liftNormal E).toAlgHom,?_⟩
  intro a
  change τ (g.liftNormal E (algebraMap F E a)) = σ a
  rw [AlgEquiv.liftNormal_commutes]
  exact DFunLike.congr_fun hg a

theorem packets_for_cover (hp : SimultaneousPackets) (A : ℤ) : CoverPackets A := by
  intro R hR ζ hζ hn
  obtain ⟨F,_,_,_,σ,Z,U,_,rfl,hU⟩ := cover_numberField A R hR ζ hζ
  have hz : Z^2+Z+1=0 := σ.injective (by simpa using hζ)
  have hnr (i : Idx) : Nonrational (1-U i) (Z-Z^2*U i) := by
    apply nonrational (e:=σ)
    simpa [Nonreal,notReal,hU] using hn i
  obtain ⟨E,_,_,_,_,_,hp'⟩ := hp F (cover_imaginary hz) (fun i => 1-U i)
    (fun i => Z-Z^2*U i) hnr
  obtain ⟨τ,hτ⟩ := extend_complex E σ
  refine ⟨E,inferInstance,inferInstance,inferInstance,τ,incl F E Z,
    fun i => incl F E (U i),hτ Z,fun i => (hτ _).trans (hU i),?_⟩
  intro i
  simpa only [map_sub,map_one,map_pow,map_mul] using hp' i

/-- Average the 24 individual estimates without assuming the roots
are distinct. All embeddings are taken in one common Galois field. -/
theorem packet_average (hc : WeightedComparison) (hp : CoverPackets A) (R : Idx → ℂ)
    (hR : ∀ z : ℂ, Read366.evalInt z (coverPoly A) = ∏ i, (z-R i))
    (ζ : ℂ) (hζ : ζ^2+ζ+1=0) (hn : ∀ i, notReal ζ (R i))
    (g : Nat.Primes → ℝ)
    (hin : ∀ p ∈ S, Inside Idx (coverPoly A) p (g p))
    (hout : ∀ p : Nat.Primes, p ∉ S → Outside Idx (coverPoly A) p) :
    mass/2 * (∑ p ∈ S, g p * Real.log p.val) - Profile366.contact/2 ≤
      mass/2*((∑ i, Real.log (archSq ζ (R i))) / 24) +
        (Spectral93.C+Spectral93.Dplus)/2 + 0.051 := by
  obtain ⟨K,f,k,G,e,Z,U,rfl,hU,hpack⟩ := hp R hR ζ hζ hn
  have he : R = fun i => e (U i) := funext fun i => (hU i).symm
  subst R
  have hz : Z^2+Z+1=0 := e.injective (by simpa using hζ)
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
  let L := fun i => archMean (1-U i) (Z-Z^2*U i) + (3/4*0.051)
  have h (i : Idx) : mass/2 * combined S (t i) - Profile366.contact/2 ≤
      mass * L i + (Spectral93.C+Spectral93.Dplus)/2 := by
    have hnr : Nonreal e (1-U i) (Z-Z^2*U i) := by simpa [Nonreal,notReal] using hn i
    have ho : Off S (1-U i) (Z-Z^2*U i) :=
      fun p hp v => off_list e _ U hR Z hz p v (hout p hp) i
    have hi : On S (1-U i) (Z-Z^2*U i) (t i) := fun p hp v => (hu p v hp).1 i
    obtain ⟨T,hT,hb⟩ := cover_prices hi
    have hnon := nonrational hnr
    have hmark : AtMark (1-U i) (Z-Z^2*U i) 0.051 :=
      fun _ ht hs => local_comparison hc (hpack i) (cover_imaginary hz) hnon ht hs
    have hg := finite_mark (by norm_num) hmark hnon ho hT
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

theorem packet_upper {a b : ℕ} (ha : 36 ≤ a) (h : Neighbours a b)
    (hc : WeightedComparison) (hp : CoverPackets (orient a b)) :
    Profile366.excess a b ≤ 3/2 * 0.051 := by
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
  have bound := packet_average (S:=S) hc hp R he hexRoot (zeta_eq u.1 u.2) hN (fun p => g p.val) hin hout
  have hsum : (∑ p ∈ S, g p.val * Real.log p.val) = localSum a b (usePlan a) :=
    Finset.sum_subtype_of_mem (fun r => g r * Real.log r) (fun _ hp => prime_mem hp)
  rw [hsum,hH,mark_height _ _ _ u.1 u.2] at bound
  unfold excess mass
  unfold mass at bound
  linarith only [bound]

theorem cover_solution (hc : WeightedComparison)
    (hp : ∀ a : ℕ, 2^60 < a → CoverPackets (-(a:ℤ))) (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) := by
  rintro ⟨m,hm,h2,h3⟩
  obtain ⟨hw,_,ha⟩ := outside200 scan hm h2 h3
  have h : Neighbours (m+1) m := ⟨Nat.succ_pos _,hm,h3,h2,.inr rfl⟩
  have ho : orient (m+1) m = -((m+1:ℕ):ℤ) := by simp [orient]
  have hhi := packet_upper (by omega) h hc (by rw [ho]; exact hp _ ha)
  have hlo := violation200_strong ha.le h hw.le
  have hb : 0 ≤ max 0 (0.0102 * (Real.log (m+1:ℕ) - 100*Real.log 2)) := le_max_left ..
  linarith only [hhi,hlo,hb]

theorem simultaneous_solution (hc : WeightedComparison) (hp : SimultaneousPackets)
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  cover_solution hc (fun _ _ => packets_for_cover hp _) scan

end
end Global366.SlotEnergy

#print Global366.SlotEnergy.SimultaneousPackets
#print Global366.SlotEnergy.CoverPackets
#print axioms Global366.SlotEnergy.extend_complex
#print axioms Global366.SlotEnergy.packets_for_cover
#print axioms Global366.SlotEnergy.packet_average
#print axioms Global366.SlotEnergy.packet_upper
#check Global366.SlotEnergy.cover_solution
#print axioms Global366.SlotEnergy.cover_solution
#check Global366.SlotEnergy.simultaneous_solution
#print axioms Global366.SlotEnergy.simultaneous_solution
