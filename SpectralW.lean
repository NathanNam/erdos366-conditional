import SourceArch
import SourceContact
import ChartLift
import FromPoint

/-! Fixed-data version of the unrestricted-weights formula (W-capped).
One constant nonrational mark. The metric, 1/2/1 order profile and
allowed reading orders are fixed. This is an input proposition. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}


def Nonrational (x y : E) := y ≠ 0 ∧ ∀ q : ℚ, x ≠ q*y

def heightAt (x y : E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight * logSize p v x y

def projective (x y : E) := archMean x y + ∑' p, heightAt x y p

def Wdata (x y : E) (T : Family E) :=
  (∀ p : Nat.Primes, ∀ v : PPlace E p.val, Fits (T p v) (atPlace p v x) (atPlace p v y)) ∧
  ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ v : PPlace E p.val, (T p v).w = 0

def sourceGain (T : Family E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight * (D (T p v) * Real.log p.val - Cprime p/2)

def sourceCost (T : Family E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight *
    ((T p v).w * Real.log p.val * max (flagHeight (T p v).f) (-Bsource/2))

/-- The source formula with the permitted positive reflection sign.
D is in units of v(p)=1. The applied weight at v is w times log p.
The expression over primes includes every place, including zero weights.
HasSum states convergence explicitly. -/
def SpectralW : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (x y : E),
    Nonrational x y → ∀ T : Family E, Wdata x y T →
      ∃ G : ℝ, HasSum (sourceGain T) G ∧
        G ≤ Rsource * projective x y + Asource/2 + ∑' p, sourceCost T p

theorem nonrational {e : E →ₐ[ℚ] ℂ} {x y : E} (h : Nonreal e x y) :
    Nonrational x y := by
  constructor
  · rintro rfl
    exact h (by simp)
  · intro q hx
    apply h
    rw [hx,map_mul,map_ratCast,map_mul (starRingEnd ℂ),map_ratCast]
    ring

theorem remove_cap (f : Flag) : max (flagHeight f) (-Bsource/2) = flagHeight f := by
  rw [flagHeight,f.height,Bsource_eq]
  exact max_eq_left (by linarith [f.height_pos,Real.log_nonneg (show (1:ℝ) ≤ 15 by norm_num)])

theorem height_eq {x y : E} (S : Finset Nat.Primes) (ho : Off S x y) :
    projective x y = height S x y := by
  have hv (p : Nat.Primes) (hp : p ∉ S) : heightAt x y p = 0 := by
    simp [heightAt,unit_size S ho p hp]
  exact congrArg (archMean x y + ·) (hasSum_sum_of_ne_finset_zero hv).tsum_eq

def netAt (T : Family E) (p : Nat.Primes) :=
  ∑ v : PPlace E p.val, v.place.weight * net (T p v)

theorem net_eq (T : Family E) (p : Nat.Primes) :
    sourceGain T p - sourceCost T p + Cprime p/2 = netAt T p := by
  have hv : Cprime p/2 = ∑ v : PPlace E p.val, v.place.weight * (Cprime p/2) := by
    rw [← Finset.sum_mul,sum_weights,one_mul]
  unfold sourceGain sourceCost netAt
  conv_lhs => rhs; rw [hv]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [remove_cap,net]
  ring

theorem extend_data {x y : E} {S : Finset Nat.Primes} {T : Family E} (ho : Off S x y)
    (hi : admissible S x y T) :
    ∃ U : Family E, Wdata x y U ∧ (∀ p ∈ S, U p = T p) ∧
      ∀ p ∉ S, 0 ≤ netAt U p := by
  have chooseOff (p : Nat.Primes) (v : PPlace E p.val) : ∃ t : Test p,
      Fits t (atPlace p v x) (atPlace p v y) ∧ (p ∈ S → t=T p v) ∧
      (p ∉ S → t.w=0 ∧ 0 ≤ net t) := by
    by_cases hp : p ∈ S
    · exact ⟨_,hi p hp v,fun _ => rfl,fun h => False.elim (h hp)⟩
    obtain ⟨t,ht,hw,hg⟩ := free_gain (ho p hp v) (cells _)
    exact ⟨t,ht,fun h => False.elim (hp h),fun _ => ⟨hw,hg⟩⟩
  choose U hU using chooseOff
  refine ⟨U,⟨fun p v => (hU p v).1,S,fun p hp v => ((hU p v).2.2 hp).1⟩,
    fun p hp => funext (fun v => (hU p v).2.1 hp),?_⟩
  intro p hp
  exact sum_nonneg fun v _ => mul_nonneg (Place.weight_pos v.place).le ((hU p v).2.2 hp).2

theorem point_of_W (w : SpectralW) : PointInequality := by
  intro E field nf gal e x y hn S ho T hi
  obtain ⟨U,hu,he,hg⟩ := extend_data ho hi
  obtain ⟨G,hG,hb⟩ := w E x y (nonrational hn) U hu
  have hc : Summable (sourceCost U) := by
    obtain ⟨B,hB⟩ := hu.2
    exact (hasSum_sum_of_ne_finset_zero (s:=B) (f:=sourceCost U)
      (fun p hp => by simp [sourceCost,hB p hp])).summable
  have hz : HasSum (netAt U) (G - (∑' p, sourceCost U p) + Profile366.contact/2) := by
    simpa only [net_eq] using (hG.sub hc.hasSum).add (allContact.div_const 2)
  have hle := hz.summable.sum_le_tsum S hg
  rw [hz.tsum_eq] at hle
  have eq : (∑ p ∈ S, netAt U p) = gain S T := by
    apply sum_congr rfl
    intro p hp
    rw [netAt,he p hp]
  rw [eq] at hle
  rw [Rsource_eq,Asource_eq,height_eq S ho] at hb
  linarith only [hle,hb]

theorem absolute_of_W (w : SpectralW) : Absolute := absolute_of_point (point_of_W w)

theorem captured_of_W (w : SpectralW) {a b : ℕ} (h : Weighted93.Neighbours a b) :
    a ≤ 2^60 ∨ Weighted93.weight a < 2^186 :=
  captured_of_point (point_of_W w) h

theorem route_one_W (w : SpectralW) (scan : Weighted93.Scan) :
    ¬∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  erdos366 (point_of_W w) scan

end
end Global366
#print Global366.SpectralW
#print axioms Global366.nonrational
#print axioms Global366.remove_cap
#print axioms Global366.height_eq
#print axioms Global366.net_eq
#print axioms Global366.extend_data
#print axioms Global366.point_of_W
#print axioms Global366.absolute_of_W
#print axioms Global366.captured_of_W
#check Global366.route_one_W
#print axioms Global366.route_one_W
