import EnergyPresentation

/-! A diagonal packet indexed by (automorphism, monomial). At a slot g
only rows indexed by that same g can occur. The active final rows are
identical to these packet rows, giving a determinant-one basis change
at every positive level. No extra scalar block is used. -/
namespace Global366.SlotEnergy
open SymStep GainLink.Packet MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Diagonal

section Matching
variable {K I J V : Type} [Field K] [Fintype I] [Fintype J] [AddCommGroup V] [Module K V]
  {old : I → V} {new : J → V}

def matching (K : Type) [Field K] {I J : Type} (e : J ≃ I) : Matrix J I K :=
  Matrix.of (fun j i => if e j = i then 1 else 0)

omit [Fintype I] [Fintype J] in
theorem matching_eq (e : J ≃ I) :
    (matching K e).submatrix id e = 1 := by
  ext j i
  simp [matching,Matrix.one_apply]

def matchingBasis (e : J ≃ I) (he : ∀ j, new j = old (e j))
    (hi : LinearIndependent K new) : RowBasis K old new where
  reindex := e
  change := matching K e
  independent := by
    have ho : old = fun i => new (e.symm i) := by
      funext i
      rw [he,e.apply_symm_apply]
    rw [ho]
    exact hi.comp _ e.symm.injective
  coordinates j := by
    rw [he]
    simp [matching,ite_smul]
  nonzero := by rw [matching_eq,Matrix.det_one]; exact one_ne_zero

theorem matchingBasis_det (e : J ≃ I) (he : ∀ j, new j = old (e j))
    (hi : LinearIndependent K new) : (matchingBasis e he hi).determinant = 1 := by
  change ((matching K e).submatrix id e).det = 1
  rw [matching_eq,Matrix.det_one]

def unitBasis (e : J ≃ I) (he : ∀ j, new j = old (e j))
    (hi : LinearIndependent K new) : {D : RowBasis K old new // D.determinant = 1} :=
  ⟨matchingBasis e he hi,matchingBasis_det e he hi⟩

end Matching

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {x y c d : K}

abbrev Tags (K : Type) [Field K] [NumberField K] (n : ℕ) := Aut K × Fin (n+1)
abbrev Scalar (K : Type) [Field K] [NumberField K] : Empty → Profile (Aut K) :=
  fun s => isEmptyElim s

def index : Coord n Empty → Fin (n+1) := Sum.elim id isEmptyElim

theorem index_eq (i : Coord n Empty) : Sum.inl (index i) = i := by
  cases i with
  | inl j => rfl
  | inr j => exact isEmptyElim j

theorem index_injective (n : ℕ) : Function.Injective (index (n:=n)) := by
  intro i j he
  exact (index_eq i).symm.trans ((congrArg Sum.inl he).trans (index_eq j))

def row (n : ℕ) (x y c d : K) (g : Aut K) (i : Fin (n+1)) (j : Coord n Empty) :=
  entry n i.val (index j).val (g.symm x) (g.symm y) (g.symm c) (g.symm d)

theorem row_independent (hdet : x*d-y*c = 1) (g : Aut K) (n : ℕ) :
    LinearIndependent K (row n x y c d g) := by
  have hd : g.symm x * g.symm d - g.symm y * g.symm c = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hdet,map_one]
  have hm : (powerMatrix n (g.symm x) (g.symm y) (g.symm c) (g.symm d)).det ≠ 0 := by
    rw [powerMatrix_det,hd,one_pow]
    exact one_ne_zero
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_det_ne_zero hm) a
  funext j
  have hv := congrFun ha (.inl j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hv ⊢
  exact hv

def packets (n : ℕ) (x y c d : K) (a : Tags K n) := row n x y c d a.1 a.2
def finals (n : ℕ) (x y c d : K) (g : Aut K) (_u : ℝ) (i : Coord n Empty) :=
  row n x y c d g (index i)

variable {q : Tags K n → Profile (Aut K)}

def Slots (q : Tags K n → Profile (Aut K)) : Prop :=
  ∀ a g u, 0 < u → q a g u =
    if a.1 = g then Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat a.2.val else 0

theorem active (hq : Slots q) (g : Aut K) {u : ℝ} (hu : 0 < u)
    {b : ℕ} (hb : 0 < b) (a : {j // b ≤ q j g u}) : a.val.1 = g := by
  by_contra hn
  have ha := a.2
  rw [hq _ _ _ hu,ite_eq_right hn] at ha
  exact hb.not_ge ha

def reindex (hq : Slots q) (g : Aut K) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b) :
    {i // b ≤ finalOrders (Scalar K) n g u i} ≃ {j // b ≤ q j g u} where
  toFun i := ⟨(g,index i.val),by
    rw [hq _ _ _ hu,ite_eq_left (show (g,index i.val).1 = g from rfl)]
    have hi := i.2
    rw [← index_eq i.val] at hi
    exact hi⟩
  invFun a := ⟨.inl a.val.2,by
    have ha := a.2
    rw [hq _ _ _ hu,ite_eq_left (active hq g hu hb a)] at ha
    exact ha⟩
  left_inv i := Subtype.ext (index_eq _)
  right_inv a := Subtype.ext (Prod.ext (active hq g hu hb a).symm rfl)

def activeBasis (hdet : x*d-y*c=1) (hq : Slots q) (g : Aut K) (u : ℝ)
    (hu : 0 < u) (b : ℕ) (hb : 0 < b) :
    {D : RowBasis K
      (fun j : {j // b ≤ q j g u} => packets n x y c d j.val)
      (fun i : {i // b ≤ finalOrders (Scalar K) n g u i} => finals n x y c d g u i.val)
      // D.determinant = 1} :=
  unitBasis (reindex hq g u hu b hb) (fun _ => rfl)
    ((row_independent hdet g n).comp
      (fun i : {i // b ≤ finalOrders (Scalar K) n g u i} => index i.val)
      ((index_injective n).comp Subtype.val_injective))

def system (hdet : x*d-y*c=1) (hq : Slots q) :
    RowSystem K (Tags K n) Empty n q (Scalar K) where
  packetRows := packets n x y c d
  finalRows := finals n x y c d
  basis g u hu b hb := (activeBasis hdet hq g u hu b hb).val

theorem system_det (hdet : x*d-y*c=1) (hq : Slots q)
    (g : Aut K) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b) :
    ((system hdet hq).basis g u hu b hb).determinant = 1 := by
  exact (activeBasis hdet hq g u hu b hb).property

theorem system_slotLog (hdet : x*d-y*c=1) (hq : Slots q) (g : Aut K) (u : ℝ) :
    (system hdet hq).slotLog g u = 0 := by
  have he (b : ℕ) : (system hdet hq).levelDet g u b = 1 := by
    unfold RowSystem.levelDet
    split
    · split
      · exact system_det _ _ _ _ _ _ _
      · rfl
    · rfl
  simp [RowSystem.slotLog,he,RowSystem.avgLog]

def form (hdet : x*d-y*c=1) (hq : Slots q) : Triangular (system hdet hq) x y where
  priority _ := 0
  unique := by
    intro a b _
    cases a <;> cases b <;> first | rfl | contradiction
  c := c
  d := d
  unimodular := hdet
  later _ _ _ _ _ _ h := (lt_irrefl _ h).elim
  scalar _ _ _ s := isEmptyElim s
  leading _ _ _ _ _ _ := rfl

end Diagonal

theorem diagonal_rows {K : Type} [Field K] [NumberField K] {x y c d : K} {n : ℕ}
    {q : (Aut K × Fin (n+1)) → Profile (Aut K)}
    (hdet : x*d-y*c=1)
    (hq : ∀ a g u, 0 < u → q a g u = if a.1 = g then
      Orders.order n (orderAt (1/u)) (Trace.cut 192 u).toNat a.2.val else 0) :
    ∃ r : RowSystem K (Aut K × Fin (n+1)) Empty n q (fun s => isEmptyElim s),
      Nonempty (Triangular r x y) ∧ r.IntegrableLogdet ∧ r.logdet = 0 := by
  have hz : Diagonal.Slots q := hq
  refine ⟨Diagonal.system hdet hz,⟨Diagonal.form hdet hz⟩,?_,?_⟩
  · intro g
    simp [Diagonal.system_slotLog]
  · simp [RowSystem.logdet,Diagonal.system_slotLog]

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Diagonal.matchingBasis_det
#print axioms Global366.SlotEnergy.Diagonal.row_independent
#print axioms Global366.SlotEnergy.Diagonal.active
#print axioms Global366.SlotEnergy.Diagonal.system_det
#print axioms Global366.SlotEnergy.Diagonal.system_slotLog
#check Global366.SlotEnergy.diagonal_rows
#print axioms Global366.SlotEnergy.diagonal_rows
