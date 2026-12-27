import ChangeBase
/-! Only the product of all parameter evaluations is needed.
D is the valuation of the discriminant, summed over the branches. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

local notation "K" => ℂ_[p]
structure Frame (F : Fontaine p) (S : Type) [CommRing S] (e : ℕ) where
  up : F.A →+* S
  basis : Fin e → S
  cover : ∀ x, ∃ c : Fin e → F.A, x = ∑ l, basis l * up (c l)
  branch : ℕ → Fin e → Point p S
  restrict : ∀ s g a, (branch s g).θ (up a) = F.atShift s a
  U : Matrix (Fin e) (Fin e) ℂ_[p]
  embed : ∀ s g l, (branch s g).θ (basis l) = U g l
  w : ℕ → Fin e → S
  factor : ∀ s g, up (F.ξ s) = w s g * (branch s g).ξ
  D : ℝ
  det : VExact p.val U.det (D/2)
  product : ∀ s, VExact p.val (∏ g, (branch s g).θ (w s g)) D

namespace Frame
variable (H : Frame F S e)
def mix (s j : ℕ) : Matrix (Fin e) (Fin e) K :=
  diagonal (fun g => ((H.branch s g).θ (H.w s g))^j) * H.U

theorem mix_det (s j : ℕ) :
    VExact p.val (H.mix s j).det (((j:ℝ)+1/2)*H.D) := by
  rw [mix,det_mul,det_diagonal,prod_pow]
  convert ((H.product s).pow j).mul H.det using 1
  ring

theorem scaled_det (s j : ℕ) {z : K} (hz : z ≠ 0) :
    VExact p.val (z • H.mix s j).det ((e:ℝ)*ord p z + ((j:ℝ)+1/2)*H.D) := by
  rw [det_smul,Fintype.card_fin]
  exact ((VExact.of_log hz).pow e).mul (H.mix_det s j)

theorem inject (s j : ℕ) (v : Fin e → K) :
    (∀ g, (H.mix s j *ᵥ v) g = 0) ↔ ∀ l, v l = 0 := by
  constructor
  · intro h l
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (H.mix_det s j).ne (funext h)) l
  · intro h
    rw [show v = 0 from funext h]
    simp

def pack (u : Fin e → Fin m → F.A) (r : Fin m) := ∑ l, H.basis l * H.up (u l r)

theorem surj (v : Fin m → S) : ∃ u, v = H.pack u := by
  choose c hc using fun r => H.cover (v r)
  exact ⟨fun l r => c r l,funext hc⟩

theorem pack_dot (a : Fin m → F.A) (u : Fin e → Fin m → F.A) :
    dot (H.up ∘ a) (H.pack u) = ∑ l, H.basis l * H.up (dot a (u l)) := by
  simp only [dot,pack,Function.comp_apply,mul_sum,map_sum,map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
theorem mix_formula (s j : ℕ) (g : Fin e) (a : Fin m → F.A) (b : F.A)
    (u : Fin e → Fin m → F.A) (h : ∀ l, F.ξ s ^ j ∣ dot a (u l)) :
    (H.branch s g).ξ^j ∣ dot (H.up ∘ a) (H.pack u) ∧
    output (H.branch s g) j (H.up b) (dot (H.up ∘ a) (H.pack u)) =
      (H.mix s j *ᵥ fun l => output (Point.base F s) j b (dot a (u l))) g := by
  let y l := divide (Point.base F s) j (dot a (u l))
  have hy l : dot a (u l) = F.ξ s ^ j * y l := divided (Point.base F s) j (h l)
  have he : dot (H.up ∘ a) (H.pack u) =
      (H.branch s g).ξ^j * ((H.w s g)^j * ∑ l, H.basis l * H.up (y l)) := by
    rw [H.pack_dot,mul_sum,mul_sum]
    apply sum_congr rfl
    intro l _
    rw [hy l,map_mul,map_pow,H.factor,mul_pow]
    ring
  refine ⟨⟨_,he⟩,?_⟩
  rw [output,divide_eq _ _ he,H.restrict,map_mul,map_pow,map_sum,mix,← mulVec_mulVec]
  simp only [mulVec_diagonal,map_mul,H.embed,H.restrict]
  change _ = _ * (∑ l, H.U g l * (F.atShift s (y l) / F.atShift s b))
  rw [mul_div_assoc]
  simp only [sum_div,mul_div_assoc]
end Frame

end
end Global366.Change

#print axioms Global366.Change.Frame.mix_det
#print axioms Global366.Change.Frame.mix_formula
