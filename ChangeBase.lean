import ChangeMinimum
/-! Rows on integral columns. Each visit reads the next layer. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]

def dot {A : Type} [CommRing A] (a u : Fin m → A) := ∑ r, a r * u r
theorem dot_add {A : Type} [CommRing A] (a u v : Fin m → A) :
    dot a (u+v) = dot a u + dot a v := by simp [dot,mul_add,sum_add_distrib]
theorem dot_mul {A : Type} [CommRing A] (a u : Fin m → A) (c : A) :
    dot a (c • u) = c * dot a u := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

open Classical in
def divide (P : Point p S) (j : ℕ) (x : S) : S :=
  if h : P.ξ^j ∣ x then Classical.choose h else 0

theorem divided (P : Point p S) (j : ℕ) {x : S} (hx : P.ξ^j ∣ x) :
    x = P.ξ^j * divide P j x := by
  unfold divide
  rw [dite_eq_left hx]
  exact Classical.choose_spec hx

theorem divide_eq (P : Point p S) (j : ℕ) {x y : S} (h : x = P.ξ^j * y) :
    divide P j x = y := P.quotient_unique j (divided P j ⟨y,h⟩) h

def output (P : Point p S) (j : ℕ) (b x : S) := P.θ (divide P j x) / P.θ b

structure Rows (F : Fontaine p) (ι : Type) (m : ℕ) where
  slot : ι → ℕ
  row : ι → Fin m → F.A
  den : ι → F.A
  hn : ∀ i, F.atShift (slot i) (den i) ≠ 0

namespace Rows
variable (B : Rows F ι m)
def pt (i : ι) := Point.base F (B.slot i)
def discount (i : ι) := 1/(p.val:ℝ)^(B.slot i)
def ker (k : ι → ℕ) : Submodule F.A (Fin m → F.A) where
  carrier := {u | ∀ i, (B.pt i).ξ^(k i) ∣ dot (B.row i) u}
  zero_mem' := fun _ => by simp [dot]
  add_mem' := fun {u v} hu hv i => by rw [dot_add]; exact dvd_add (hu i) (hv i)
  smul_mem' := fun c u hu i => by rw [dot_mul]; exact dvd_mul_of_dvd_right (hu i) _
def read (i : ι) (j : ℕ) (u : Fin m → F.A) :=
  output (B.pt i) j (B.den i) (dot (B.row i) u)

theorem read_at {i : ι} {j : ℕ} {u : Fin m → F.A} {x : F.A}
    (h : dot (B.row i) u = (B.pt i).ξ^j*x) :
    B.read i j u = F.atShift (B.slot i) x / F.atShift (B.slot i) (B.den i) := by
  rw [read,output,divide_eq _ _ h]
  rfl
theorem linear (k : ι → ℕ) (i : ι) :
    IsRead F (B.ker k) (B.slot i) (B.read i (k i)) := by
  constructor
  · intro u hu v hv
    obtain ⟨x,hx⟩ := hu i
    obtain ⟨y,hy⟩ := hv i
    have he : dot (B.row i) (u+v) = (B.pt i).ξ^(k i)*(x+y) := by
      rw [dot_add,hx,hy,mul_add]
    rw [B.read_at he,B.read_at hx,B.read_at hy,map_add,add_div]
  · intro c u hu
    obtain ⟨x,hx⟩ := hu i
    have he : dot (B.row i) (c • u) = (B.pt i).ξ^(k i)*(c*x) := by
      rw [dot_mul,hx,mul_left_comm]
    rw [B.read_at he,B.read_at hx,map_mul,mul_div_assoc]

theorem read_zero {k : ι → ℕ} {u : Fin m → F.A} (hu : u ∈ B.ker k) (i : ι) :
    B.read i (k i) u = 0 ↔ (B.pt i).ξ^(k i+1) ∣ dot (B.row i) u := by
  rw [read,output,(B.pt i).next_iff (k i) (divided _ _ (hu i)),div_eq_zero_iff]
  exact or_iff_left (B.hn i)

variable [DecidableEq ι]
def inc (k : ι → ℕ) (i l : ι) := k l + if l = i then 1 else 0

theorem next (k : ι → ℕ) (i : ι) (u : Fin m → F.A) :
    u ∈ B.ker (inc k i) ↔ u ∈ B.ker k ∧ B.read i (k i) u = 0 := by
  constructor
  · intro h
    have hu : u ∈ B.ker k := fun j =>
      (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (h j)
    exact ⟨hu,(B.read_zero hu i).mpr (by simpa only [inc,ite_true] using h i)⟩
  · rintro ⟨hu,hz⟩ l
    by_cases hl : l=i
    · subst l
      simpa only [inc,ite_true] using (B.read_zero hu i).mp hz
    · simpa [inc,hl] using hu l

theorem fg_next {k : ι → ℕ} (hk : (B.ker k).FG) (i : ι) :
    (B.ker (inc k i)).FG :=
  (minKernel F _ _ _ _ hk (B.linear k i) (B.next k i)).1
end Rows

end
end Global366.Change

#print axioms Global366.Change.Rows.fg_next
