import PivotContact
import PivotSchedule
import BriefSource

/-! Specialization to the actual base Fontaine ring, with eight
nonnegative shifts covering the cutoff 192 at every prime. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Finset PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p : Nat.Primes} (F : Fontaine p) {m : ℕ}

def points (F : Fontaine p) (m : ℕ) (i : Fin m) := Point.base F i.val
def shifted (T : Fin m → Quad F.A) (U : F.A) (i : Fin m) := (T i).scale (U^2)
def denominators (V : Fin m → F.A) (U : F.A) (i : Fin m) := V i * U

theorem fontaine_schedule (n : ℕ) (he : Even n) (T : Fin m → Quad F.A)
    (V : Fin m → F.A) (U : F.A)
    (hV : ∀ i, F.atShift i.val (V i) ≠ 0)
    (hU : ∀ i : Fin m, F.atShift i.val U ≠ 0)
    (hT : ∀ i, F.atShift i.val (T i).det = (F.atShift i.val (V i))^2)
    (a t : Fin m → ℕ) (ht : ∀ i, a i ≤ 2*t i)
    (L M : List (Fin m)) (hL : ∀ i, L.count i = a i)
    (hM : ∀ i, M.count i = Orders.offset n (a i) (t i)) :
    powerCost (points F m) (fontaineData p m) (denominators F V U) n (shifted F T U) L M =
      Orders.J n * (twoCost (points F m) (fontaineData p m) (denominators F V U)
        (shifted F T U) L - (fontaineData p m).C (fun i => (a i:ℝ))/2) +
        (n+1:ℝ)*(fontaineData p m).C (fun i => (n:ℝ)*t i) := by
  have hw (i : Fin m) : (points F m i).θ (denominators F V U i) ≠ 0 := by
    change F.atShift i.val (V i * U) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (hV i) (hU i)
  have hc : Contacts (points F m) (fontaineData p m) := fun _ _ h => fontaine_contact F h
  apply schedule _ _ _ hw hc n he _ _ a t ht L M hL hM
  intro i
  have heq : (points F m i).θ (shifted F T U i).det =
      ((points F m i).θ (denominators F V U i))^2 := by
    change F.atShift i.val ((T i).scale (U^2)).det = (F.atShift i.val (V i * U))^2
    rw [Quad.det_scale,map_mul,map_pow,hT,map_mul,mul_pow]
  rw [heq]
  simpa only [weight,ord,Nat.cast_ofNat] using (VExact.of_log (p:=p.val) (hw i)).pow 2

def levels (p : Nat.Primes) (u : ℝ) (i : Fin 8) := orderAt (1/((p.val:ℝ)^i.val*u))
def traceLevels (p : Nat.Primes) (u : ℝ) (i : Fin 8) :=
  (Trace.cut 192 ((p.val:ℝ)^i.val*u)).toNat

theorem enough_slots (p : Nat.Primes) (u : ℝ) (hu : 1 ≤ u) (s : ℕ) (hs : 8 ≤ s) :
    orderAt (1/((p.val:ℝ)^s*u)) = 0 ∧ Trace.cut 192 ((p.val:ℝ)^s*u) = 0 := by
  have hp := show (2:ℝ) ≤ p.val by exact_mod_cast p.prop.two_le
  have h : (192:ℝ) ≤ (p.val:ℝ)^s*u := calc
    _ ≤ (2:ℝ)^8 := by norm_num
    _ ≤ (p.val:ℝ)^8 := pow_le_pow_left₀ (by norm_num) hp _
    _ ≤ (p.val:ℝ)^s := pow_le_pow_right₀ (by linarith) hs
    _ ≤ (p.val:ℝ)^s*u := le_mul_of_one_le_right (by positivity) hu
  constructor
  · by_contra hn
    have := ((Trace.order_support (show 0 < (p.val:ℝ)^s*u by linarith)).mp hn).2
    linarith
  · by_contra hn
    exact h.not_gt (Trace.cut_support hn).2

theorem envelope (p : Nat.Primes) {u : ℝ} (hu : 1 ≤ u) (i : Fin 8) :
    levels p u i ≤ 2 * traceLevels p u i := by
  have hp := zero_lt_one.trans (Read366.pgt p)
  have h := Trace.order_le_twice (by norm_num : (5:ℝ) ≤ 192)
    (mul_pos (pow_pos hp i.val) (zero_lt_one.trans_le hu))
  unfold levels traceLevels
  omega

def visits {r : ℕ} (a : Fin r → ℕ) : List (Fin r) :=
  (univ : Finset (Fin r)).toList.flatMap (fun i => List.replicate (a i) i)

theorem visits_count {r : ℕ} (a : Fin r → ℕ) (i : Fin r) : (visits a).count i = a i := by
  rw [visits,List.count_flatMap,← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp only [Finset.toList_toFinset,Function.comp_apply,List.count_replicate,beq_iff_eq]
  simp

def L192 (p : Nat.Primes) (u : ℝ) := visits (levels p u)
def M192 (p : Nat.Primes) (u : ℝ) (n : ℕ) :=
  visits (fun i => Orders.offset n (levels p u i) (traceLevels p u i))

theorem finite_W10 (n : ℕ) (he : Even n) (u : ℝ) (hu : 1 ≤ u)
    (T : Fin 8 → Quad F.A) (V : Fin 8 → F.A) (U : F.A)
    (hV : ∀ i, F.atShift i.val (V i) ≠ 0) (hU : ∀ i : Fin 8, F.atShift i.val U ≠ 0)
    (hT : ∀ i, F.atShift i.val (T i).det = (F.atShift i.val (V i))^2) :
    powerCost (points F 8) (fontaineData p 8) (denominators F V U) n (shifted F T U)
      (L192 p u) (M192 p u n) =
    Orders.J n * (twoCost (points F 8) (fontaineData p 8) (denominators F V U)
        (shifted F T U) (L192 p u) - (fontaineData p 8).C (fun i => (levels p u i:ℝ))/2) +
        (n+1:ℝ)*(fontaineData p 8).C (fun i => (n:ℝ)*traceLevels p u i) :=
  fontaine_schedule F n he T V U hV hU hT _ _ (envelope p hu) _ _
    (visits_count _) (visits_count _)

end
end Global366.SymStep
#print axioms Global366.SymStep.fontaine_schedule
#print axioms Global366.SymStep.enough_slots
#print axioms Global366.SymStep.visits_count
#check Global366.SymStep.finite_W10
#print axioms Global366.SymStep.finite_W10
