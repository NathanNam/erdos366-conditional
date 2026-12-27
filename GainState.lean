import RealApplication
import DirectComparison

/-! An explicit correspondence between kernels on the two column types. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

abbrev Key := Fin 8 × Fin 2
def key (i : Fin 8) : Key := (i,1)
def pairCol (Y : Fin 2 → F.A) : Col F := (Y 1,Y 0)
theorem onto_pair (X : Col F) : ∃ Y, pairCol (F:=F) Y = X :=
  ⟨![X.2,X.1],rfl⟩

structure Link (F : Fontaine p) (z : ℂ_[p]) (U : F.A) where
  rows : Rows F Key 2
  scale : Key → ℂ_[p]
  indep : rows.Independent
  nonzero : ∀ j, scale j ≠ 0
  shift : ∀ j, F.atShift j U ≠ 0
  slot : ∀ i, rows.slot (key i) = i.val
  lift : ∀ i (Y : Fin 2 → F.A), ∃ y : DualNumber ℂ_[p],
    Represents F i.val U z (pairCol (F:=F) Y) y ∧
    rows.read (key i) 0 Y / scale (key i) = fst y ∧
    (fst y = 0 → rows.read (key i) 1 Y / scale (key i) = -snd y)

variable (B : Link F z U) {k : Key → ℕ} {H : Col F → Prop} {i : Fin 8}

def State (k : Key → ℕ) (H : Col F → Prop) :=
  (B.rows.ker k).FG ∧ ∀ Y, Y ∈ B.rows.ker k ↔ H (pairCol (F:=F) Y)

theorem start : State B 0 (fun _ => True) := by
  unfold State
  rw [Rows.ker_zero]
  exact ⟨Module.Finite.fg_top, fun _ => iff_of_true Submodule.mem_top trivial⟩

theorem agree (i : Fin 8) (Y : Fin 2 → F.A) {y : DualNumber ℂ_[p]}
    (hy : Represents F i.val U z (pairCol (F:=F) Y) y) :
    B.rows.read (key i) 0 Y / B.scale (key i) = fst y ∧
    (fst y = 0 → B.rows.read (key i) 1 Y / B.scale (key i) = -snd y) := by
  obtain ⟨b,hb,e⟩ := B.lift i Y
  have h : IsUnit (F.dual (F.frob i.val U)) := by
    rw [isUnit_iff_isUnit_fst, F.fst_dual, isUnit_iff_ne_zero]
    exact B.shift _
  have : b = y := h.mul_left_cancel (hb.trans hy.symm)
  exact this ▸ e

def bump (k : Key → ℕ) (i : Fin 8) := Rows.inc k (key i)
theorem at_bump (hi : k (key i) = 0) : bump k i (key i) = 1 := by
  simp [bump,Rows.inc,hi]

theorem zero_read {a : ℕ} {Y : Fin 2 → F.A} {y : ℂ_[p]}
    (h : B.rows.read (key i) a Y / B.scale (key i) = y) :
    B.rows.read (key i) a Y = 0 ↔ y = 0 := by
  rw [← h, div_eq_zero_iff,or_iff_left (B.nonzero _)]

theorem next_one (hk : State B k H) (hi : k (key i) = 0) :
    State B (bump k i) (fun X => H X ∧ K1 F z U i.val X) := by
  refine ⟨B.rows.fg_next hk.1 _,fun Y => ?_⟩
  obtain ⟨y,hy,h1,_⟩ := B.lift i Y
  rw [bump,Rows.next,hi,hk.2,zero_read B h1]
  simp only [K1_iff F (B.shift _) hy]

theorem next_two (hk : State B k H) (hi : k (key i) = 0) :
    State B (bump (bump k i) i) (fun X => H X ∧ K2 F z U i.val X) := by
  have hk' := next_one B hk hi
  refine ⟨B.rows.fg_next hk'.1 _,fun Y => ?_⟩
  obtain ⟨y,hy,_,h2⟩ := B.lift i Y
  rw [show bump (bump k i) i = Rows.inc (bump k i) (key i) from rfl,
    Rows.next,at_bump hi,hk'.2]
  simp only [K1_iff F (B.shift _) hy,K2_iff F (B.shift _) hy]
  constructor
  · rintro ⟨⟨h,h0⟩,hw⟩
    exact ⟨h,TrivSqZeroExt.ext h0 (neg_eq_zero.mp ((zero_read B (h2 h0)).mp hw))⟩
  · rintro ⟨h,hy0⟩
    subst y
    exact ⟨⟨h,rfl⟩,(zero_read B (h2 rfl)).mpr (neg_zero)⟩

end
end Global366.GainLink
#print axioms Global366.GainLink.next_one
#print axioms Global366.GainLink.next_two
