import PivotSchedule

/-! Simultaneous kernels and individual attainable readings in the
full-list phase, expressed on the original columns of that phase. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets PivotMean Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} {A ι : Type} [CommRing A]
variable (P : ι → Point p A) (n : ℕ)

def tailKernel (S : ι → Matrix (Fin (n+1)) (Fin (n+1)) A) (k : ι → ℕ) (u : (Fin (n+1) → A)) : Prop :=
  ∀ i r, (P i).ξ^(k i) ∣ (S i *ᵥ u) r

structure TailChart (S T : ι → Matrix (Fin (n+1)) (Fin (n+1)) A) (k : ι → ℕ) where
  map : (Fin (n+1) → A) → (Fin (n+1) → A)
  inj : Function.Injective map
  onto : ∀ u, tailKernel P n S k u → ∃ v, map v = u
  eqn : ∀ i r v, (S i *ᵥ map v) r = (P i).ξ^(k i)*(T i *ᵥ v) r

/-- Divide every output at slot i by its previously attained power.
Earlier rows in this list must vanish after evaluation. -/
def tailValues (W : ι → A) (S : ι → Matrix (Fin (n+1)) (Fin (n+1)) A) (k : ι → ℕ) (i : ι) (r : Fin (n+1)) : Set ℝ :=
  {x | ∃ u : (Fin (n+1) → A), tailKernel P n S k u ∧ ∃ y : (Fin (n+1) → A),
    (∀ j, (S i *ᵥ u) j = (P i).ξ^(k i) * y j) ∧
    (∀ l, l < r → ((P i).θ (W i)^n)⁻¹ * (P i).θ (y l) = 0) ∧
    ((P i).θ (W i)^n)⁻¹ * (P i).θ (y r) ≠ 0 ∧
    ord p (((P i).θ (W i)^n)⁻¹ * (P i).θ (y r)) = x}

namespace TailChart
variable {P n} {S T : ι → Matrix (Fin (n+1)) (Fin (n+1)) A} {k : ι → ℕ}

def start (P : ι → Point p A) (n : ℕ) (S : ι → Matrix (Fin (n+1)) (Fin (n+1)) A) : TailChart P n S S 0 where
  map := id
  inj := Function.injective_id
  onto u _ := ⟨u,rfl⟩
  eqn _ _ _ := by simp

theorem valid (C : TailChart P n S T k) (v : (Fin (n+1) → A)) : tailKernel P n S k (C.map v) :=
  fun i r => ⟨_,C.eqn i r v⟩

theorem values (C : TailChart P n S T k) (W : ι → A) (i : ι) (r : Fin (n+1)) :
    tailValues P n W S k i r = listValues (normalized P n W T i) r := by
  ext x
  constructor
  · rintro ⟨u,hu,y,hy,h0,hne,hx⟩
    obtain ⟨v,rfl⟩ := C.onto u hu
    have he : y = T i *ᵥ v := funext fun j =>
      (P i).quotient_unique _ (hy j) (C.eqn i j v)
    subst y
    refine ⟨(P i).θ ∘ v,fun j => (P i).small _,?_,?_,?_⟩ <;>
      simp only [normalized_apply] <;> assumption
  · rintro ⟨w,hw,h0,hne,hx⟩
    choose v hv using fun j => (P i).lift (w j) (hw j)
    have he : (P i).θ ∘ v = w := funext hv
    subst w
    simp only [normalized_apply] at h0 hne hx
    exact ⟨C.map v,C.valid v,T i *ᵥ v,fun j => C.eqn i j v,h0,hne,hx⟩

variable [DecidableEq ι]
def bump (k : ι → ℕ) (i j : ι) := k j + if j=i then 1 else 0

theorem step (C : TailChart P n S T k) (i : ι)
    (hk : ∀ u, (∀ l, (P i).θ ((T i *ᵥ u) l) = 0) ↔ ∃ v : (Fin (n+1) → A), u = (P i).ξ • v) :
    Nonempty (TailChart P n S (suffixStep P n T i) (bump k i)) := by
  refine ⟨⟨fun v => C.map ((P i).ξ • v),?_,?_,?_⟩⟩
  · intro x y h
    have he : (P i).ξ • x = (P i).ξ • y := C.inj h
    exact funext fun r => (P i).reg (congrFun he r)
  · intro u hu
    obtain ⟨v,rfl⟩ := C.onto u (fun j r =>
      (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hu j r))
    have hh (l : Fin (n+1)) : (P i).θ ((T i *ᵥ v) l) = 0 := by
      apply ((P i).next_iff (k i) (C.eqn i l v)).mp
      simpa only [bump,ite_true] using hu i l
    obtain ⟨w,hw⟩ := (hk v).mp hh
    exact ⟨w,congrArg C.map hw.symm⟩
  · intro j r v
    rw [C.eqn,Matrix.mulVec_smul]
    by_cases hj : j=i
    · subst j
      simp [bump,suffixStep,pow_succ,mul_assoc]
    · simp [bump,suffixStep,hj,Matrix.smul_mulVec]

def last (P : ι → Point p A) (n : ℕ) : (ι → Matrix (Fin (n+1)) (Fin (n+1)) A) → List ι → (ι → Matrix (Fin (n+1)) (Fin (n+1)) A)
  | T,[] => T
  | T,i::M => last P n (suffixStep P n T i) M

variable [Fintype ι] (D : Data ι) (W : ι → A)

theorem walk_all (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (C : TailChart P n S T k) (m : ι → ℝ)
    (h : ∀ i, VExact p.val (normalized P n W T i).det ((n+1:ℝ)*D.z m i))
    (M : List ι) :
    Nonempty (TailChart P n S (last P n T M) (fun j => k j + M.count j)) := by
  induction M generalizing T k m with
  | nil => simpa [last] using (Nonempty.intro C)
  | cons i M ih =>
    obtain ⟨C'⟩ := C.step i (suffix_read P D n W hw T m h i).2.2
    have e : (fun j => k j + (i::M).count j) = fun j => bump k i j + M.count j := by
      funext j
      by_cases hj : j=i <;> simp [bump,hj,Ne.symm]
      omega
    rw [e,last]
    exact ih C' _ (suffix_invariant P D n W hc T m h i)

theorem whole (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (m : ι → ℝ) (h : ∀ i, VExact p.val (normalized P n W S i).det ((n+1:ℝ)*D.z m i))
    (M : List ι) :
    Nonempty (TailChart P n S (last P n S M) (fun j => M.count j)) := by
  simpa using walk_all D W hw hc (start P n S) m h M


/-- This cost uses the input matrices S throughout. Only the counts
of the previously attained lists are updated. -/
def original (P : ι → Point p A) (D : Data ι) (n : ℕ) (W : ι → A)
    (S : ι → Matrix (Fin (n+1)) (Fin (n+1)) A) (k : ι → ℕ) : List ι → ℝ
  | [] => 0
  | i::M => D.discount i * (∑ r, sInf (tailValues P n W S k i r)) +
      original P D n W S (bump k i) M

theorem original_eq (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (C : TailChart P n S T k) (m : ι → ℝ)
    (h : ∀ i, VExact p.val (normalized P n W T i).det ((n+1:ℝ)*D.z m i))
    (M : List ι) :
    original P D n W S k M = suffix P D n W T M := by
  induction M generalizing T k m with
  | nil => rfl
  | cons i M ih =>
    obtain ⟨C'⟩ := C.step i (suffix_read P D n W hw T m h i).2.2
    rw [original,suffix,ih C' _ (suffix_invariant P D n W hc T m h i)]
    simp only [C.values,listCost]

theorem total (hw : ∀ i, (P i).θ (W i) ≠ 0) (hc : Contacts P D)
    (m : ι → ℝ) (h : ∀ i, VExact p.val (normalized P n W S i).det ((n+1:ℝ)*D.z m i))
    (M : List ι) :
    original P D n W S 0 M = D.full n m M :=
  (original_eq D W hw hc (start P n S) m h M).trans (suffix_eq P D n W hw hc S m h M)

end TailChart
end
end Global366.SymStep
open Global366.SymStep
#print axioms TailChart.values
#print axioms TailChart.step
#print axioms TailChart.whole
#print axioms TailChart.original_eq
#print axioms TailChart.total
