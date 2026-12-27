import ChangePower
import ChangeTotal

/-! The change of coefficient formula on the lifted symmetric powers.
Four congruences per slot and branch suffice for all monomials,
with distinct denominators in the base and the branch. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {p : Nat.Primes} {S : Type} [CommRing S]

theorem entry_homogeneous (n i l : ℕ) (hi : i ≤ n) (a b c d t : S) :
    entry n i l (a*t) (b*t) (c*t) (d*t) = entry n i l a b c d * t^n := by
  simp only [entry,sum_mul]
  refine sum_congr rfl fun h hh => sum_congr rfl fun k hk => ?_
  have h1 := Nat.lt_succ_iff.mp (mem_range.mp hh)
  have h2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have ht : t^n = t^h * t^(i-h) * t^k * t^(n-i-k) := by
    rw [←pow_add,←pow_add,←pow_add]
    congr 1
    omega
  split
  · rw [ht,mul_pow,mul_pow,mul_pow,mul_pow]
    ring
  · rw [zero_mul]

/-- Agreement after clearing a denominator on each side. -/
def QuadAgreement {A : Type} [CommRing A] (φ : A →+* S) (z : S)
    (Y : Quad S) (D : S) (T : Quad A) (V : A) : Prop :=
  z ∣ Y.a * φ V - φ T.a * D ∧ z ∣ Y.b * φ V - φ T.b * D ∧
  z ∣ Y.c * φ V - φ T.c * D ∧ z ∣ Y.d * φ V - φ T.d * D

theorem QuadAgreement.monomial {A : Type} [CommRing A] {φ : A →+* S} {z : S}
    {Y : Quad S} {D : S} {T : Quad A} {V : A} (h : QuadAgreement φ z Y D T V)
    (U : A) (n : ℕ) (i l : Fin (n+1)) :
    z ∣ powerMatrix n (Y.a * (φ U)^2) Y.b (Y.c * (φ U)^2) Y.d i l * φ ((V * U)^n) -
      φ (powerMatrix n (T.a * U^2) T.b (T.c * U^2) T.d i l) * (D * φ U)^n := by
  have hi := Nat.lt_succ_iff.mp i.isLt
  have shift {x : S} {y : A} (he : z ∣ x*φ V - φ y*D) :
      z ∣ x*(φ U)^2 * (φ V * φ U) - φ (y*U^2) * (D*φ U) := by
    rw [map_mul,map_pow]
    convert dvd_mul_of_dvd_left he ((φ U)^3) using 1
    ring
  have plain {x : S} {y : A} (he : z ∣ x*φ V - φ y*D) :
      z ∣ x * (φ V * φ U) - φ y * (D*φ U) := by
    rw [← mul_assoc,← mul_assoc,← sub_mul]
    exact dvd_mul_of_dvd_left he _
  have e := rho_congr n i.val l.val (shift h.1) (plain h.2.1) (shift h.2.2.1) (plain h.2.2.2)
  rw [rho,rho,entry_homogeneous n i.val l.val hi,entry_homogeneous n i.val l.val hi] at e
  simp only [powerMatrix,Matrix.of_apply,entry_map,map_pow,map_mul] at e ⊢
  exact e

variable {e d : ℕ} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
variable {q : ℚ} {U : F.A} (H : Frame F S e) (X : Model F s Q d)
    (hU : RationalShift F q U) (n : ℕ) (Y : Fin 8 → Fin e → Quad S)
    (D : Fin 8 → Fin e → S) (hd : ∀ (i : Fin 8) g, (H.branch i.val g).θ (D i g) ≠ 0)

def BranchRows : Prop :=
  ∀ (i : Fin 8) g, QuadAgreement H.up ((H.branch i.val g).ξ^d) (Y i g) (D i g) (X.T i) (X.V i)

def modelExtension : Extension H (modelRows X hU n) where
  row r g := powerMatrix n ((Y r.1 g).a*(H.up U)^2) (Y r.1 g).b
    ((Y r.1 g).c*(H.up U)^2) (Y r.1 g).d r.2
  den r g := (D r.1 g * H.up U)^n
  hn r g := by
    change (H.branch r.1.val g).θ ((D r.1 g * H.up U)^n) ≠ 0
    rw [map_pow,map_mul,H.restrict]
    exact pow_ne_zero _ (mul_ne_zero (hd r.1 g) (hU.2 r.1.val).ne)

theorem modelExtension_compatible (hc : BranchRows H X Y D)
    (a : Fin 8 × Fin (n+1) → ℕ) (ha : ∀ r, a r ≤ d) :
    (modelExtension H X hU n Y D hd).Compatible a := by
  rintro ⟨i,j⟩ g l
  exact (pow_dvd_pow (H.branch i.val g).ξ (ha (i,j))).trans ((hc i g).monomial U n j l)

theorem modelExtension_finite (hc : BranchRows H X Y D)
    (a : Fin 8 × Fin (n+1) → ℕ) (ha : ∀ r, a r ≤ d)
    (L : List (Fin 8 × Fin (n+1))) (hl : ∀ r, L.count r = a r) :
    (modelExtension H X hU n Y D hd).Attained 0 L ∧
    (modelExtension H X hU n Y D hd).Split a ∧
    (modelExtension H X hU n Y D hd).cost 0 L =
      (e:ℝ) * (modelRows X hU n).cost 0 L + H.D/2 * (modelRows X hU n).squareSum a :=
  (modelExtension H X hU n Y D hd).finite (model_independent X hU n) a
    (modelExtension_compatible H X hU n Y D hd hc a ha) L (by
      intro r
      rw [← hl r]
      clear hl
      induction L with
      | nil => rfl
      | cons x L ih =>
        simp only [List.count_cons,beq_iff_eq,ih])

end
end Global366.Change
#print axioms Global366.Change.QuadAgreement.monomial
#print axioms Global366.Change.modelExtension_compatible
#print axioms Global366.Change.modelExtension_finite
