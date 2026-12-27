import Point
import JointInf

/-! The real joint pivots are well defined. The one-mark comparison
implies the polynomial inequality, and the arithmetic reduction follows. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}


theorem cells (F : Fontaine p) (s : ℂ_[p]) (hs : VBound p.val s 0) : Cells F s := by
  intro K hK w a b ha hab hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
  rcases hK with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pivots1 F s hs ha hab hw
  · exact pivots2 F s hs ha hab hw
  · exact pivots21 F s hs ha hab hw
  · exact pivots22 F s hs ha hab hw
  · exact pivots12 F s hs ha hab hw
  · exact pivots121 F s hs ha hab hw

theorem comparison_of_point (q : PointInequality) : OneMark := by
  intro E f k G e x y hn S t ho hi
  have hh (p : Nat.Primes) (v : PPlace E p.val) :
      ∃ u : Test p, p ∈ S → Fits u (atPlace p v x) (atPlace p v y) ∧
        mass/2*t p v *Real.log p.val + mass*logSize p v x y ≤ net u := by
    by_cases hp : p ∈ S
    · obtain ⟨u,hu,hb⟩ := pick_price (hi p hp v) (cells _)
      rw [norm_atPlace,norm_atPlace] at hb
      exact ⟨u,fun _ => ⟨hu,hb⟩⟩
    · exact ⟨⟨⟨1,0,0,1,by decide⟩,0,0,false⟩,fun h => False.elim (hp h)⟩
  choose T hT using hh
  have hg := q E e x y hn S ho T (fun p hp v => (hT p v hp).1)
  have ha : mass/2*combined S t + mass*finiteHeight S x y ≤ gain S T := by
    unfold combined finiteHeight gain
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro v _
    exact le_trans (by apply le_of_eq; ring)
      (mul_le_mul_of_nonneg_left (hT p v hp).2 (Place.weight_pos v.place).le)
  unfold height at hg
  linarith only [ha,hg]

theorem absolute_of_point (q : PointInequality) : Absolute :=
  absolute_of_one (comparison_of_point q)

theorem captured_of_point (q : PointInequality) {a b : ℕ} (h : Weighted93.Neighbours a b) :
    a ≤ 2^60 ∨ Weighted93.weight a < 2^186 :=
  Read366.captured (specialize (absolute_of_point q)) h

theorem erdos366 (spectral : PointInequality) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  route_one (absolute_of_point spectral) scan

end
end Global366
#print axioms Global366.cells
#print axioms Global366.comparison_of_point
#print axioms Global366.absolute_of_point
#print axioms Global366.captured_of_point
#check Global366.erdos366
#print axioms Global366.erdos366
