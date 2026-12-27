import MinKernel
import JointGains

/-! Successive readings preserve finite generation. On the first kernel
the extra term in the dual-number product vanishes, so the second
reading is also semilinear and its largest norm is attained. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {p : Nat.Primes} (F : Fontaine p)

def Good (H : Col F → Prop) : Prop :=
  ∃ S : Submodule F.A (Col F), S.FG ∧ ∀ x, x ∈ S ↔ H x

theorem good_all : Good F (fun _ => True) :=
  ⟨⊤,Module.Finite.fg_top,by simp⟩

private theorem readStep (j : ℕ) {H : Col F → Prop} (h : Good F H) (r : Col F → ℂ_[p])
    (ha : ∀ X Y, r (X+Y) = r X + r Y)
    (hm : ∀ c : F.A, ∀ X, H X → r (c • X) = F.atShift j c * r X) :
    Good F (fun X => H X ∧ r X = 0) ∧
    ∃ X, H X ∧ ∀ Y, H Y → ‖r Y‖ ≤ ‖r X‖ := by
  obtain ⟨S,hS,hs⟩ := h
  have hr : IsRead F S j r :=
    ⟨fun X _ Y _ => ha X Y, fun c X hx => hm c X ((hs X).mp hx)⟩
  let T : Submodule F.A (Col F) :=
    { carrier := {X | X ∈ S ∧ r X = 0}
      zero_mem' := ⟨S.zero_mem,by simpa using hr.2 0 0 S.zero_mem⟩
      add_mem' := by
        rintro X Y ⟨hx,hx'⟩ ⟨hy,hy'⟩
        exact ⟨S.add_mem hx hy,by rw [ha,hx',hy',add_zero]⟩
      smul_mem' := by
        rintro c X ⟨hx,hx'⟩
        exact ⟨S.smul_mem c hx,by rw [hr.2 c X hx,hx',mul_zero]⟩ }
  have ht : ∀ X, X ∈ T ↔ X ∈ S ∧ r X = 0 := fun _ => Iff.rfl
  obtain ⟨hT,X,hx,hmax⟩ := minKernel F j S T r hS hr ht
  exact ⟨⟨T,hT,fun X => by rw [ht,hs]⟩,X,(hs X).mp hx,
    fun Y hy => hmax Y ((hs Y).mpr hy)⟩

variable (s : ℂ_[p]) (R : F.A) (j : ℕ)

private theorem valueAdd (X Y : Col F) :
    value F j R s (X+Y) = value F j R s X + value F j R s Y := by
  simp only [value,Prod.fst_add,Prod.snd_add,mul_add,map_add]
  ring

private theorem valueSmul (c : F.A) (X : Col F) :
    value F j R s (c • X) = F.dual (F.frob j c) * value F j R s X := by
  change value F j R s (c * X.1,c * X.2) = _
  simp only [value,map_mul]
  ring

theorem bestRead {H : Col F → Prop} (h : Good F H) :
    Good F (fun X => H X ∧ first F j R s X = 0) ∧
    Good F (fun X => H X ∧ (first F j R s X = 0 ∧ second F j R s X = 0)) ∧
    (∃ X, H X ∧ ∀ Y, H Y → ‖first F j R s Y‖ ≤ ‖first F j R s X‖) ∧
    (∃ X, H X ∧ first F j R s X = 0 ∧ ∀ Y, H Y → first F j R s Y = 0 →
      ‖second F j R s Y‖ ≤ ‖second F j R s X‖) := by
  have h₁ := readStep F j h (first F j R s)
    (fun X Y => by rw [first,valueAdd,fst_add]; rfl)
    (fun c X _ => by rw [first,valueSmul,fst_mul,F.fst_dual]; rfl)
  have h₂ := readStep F j h₁.1 (second F j R s)
    (fun X Y => by simp only [second,valueAdd,snd_add,neg_add])
    (fun c X hx => by
      have hz : fst (value F j R s X) = 0 := hx.2
      simp only [second,valueSmul,DualNumber.snd_mul,hz,mul_zero,add_zero,F.fst_dual,
        Fontaine.atShift_apply,mul_neg])
  obtain ⟨X,⟨hx,hx'⟩,hm⟩ := h₂.2
  exact ⟨h₁.1,by simpa only [and_assoc] using h₂.1,h₁.2,X,hx,hx',
    fun Y hy hy' => hm Y ⟨hy,hy'⟩⟩

end
end Global366
#print axioms Global366.good_all
#print axioms Global366.bestRead
