import EnergyPair
import EnergyTrace

/-! Aligned contacts for profiles supported on [1,192). The discount
belongs to the evaluating slot. Coincident branches at the same shift
are omitted. All other ordered pairs enter with coefficient one half. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

def kernel (v : PPlace K p.val) (i j : Fin 8) (g h : Aut K) :=
  raw (actual (prism p) K) i j (atBranch v g) (atBranch v h)

def pairTotal (v : PPlace K p.val) (a : Fin 8 → Aut K → ℝ) :=
  (∑ i : Fin 8, ∑ j : Fin 8, 1/(p.val:ℝ)^i.val *
    ∑ g, ∑ h, kernel v i j g h * a j h * a i g) / 2

def contactFn (v : PPlace K p.val) (q : Profile (Aut K)) (u : ℝ) :=
  pairTotal v (fun i g => q g ((p.val:ℝ)^i.val*u))

def contactAt (v : PPlace K p.val) (q : Profile (Aut K)) := vol p (contactFn v q)
def contactPrime (q : Profile (Aut K)) (p : Nat.Primes) :=
  ∑ v : PPlace K p.val, v.place.weight * contactAt v q
def contact (q : Profile (Aut K)) := ∑' p, contactPrime q p

theorem pairTotal_common (v : PPlace K p.val) (a : Fin 8 → ℝ) :
    pairTotal v (fun i _ => a i) = branchContact (prism p) K (branches p K) a := by
  unfold pairTotal branchContact kernel
  simp only [← sum_mul, raw_sum]
  simp only [sum_mul,mul_assoc]

theorem contactAt_common (v : PPlace K p.val) :
    contactAt v (common K) =
      Module.finrank ℚ K * Fixed.localContact p + disc p K / 2 * Fixed.S := by
  have h : contactFn v (common K) = branchHigh (prism p) K (branches p K) 1 := by
    funext u
    simp only [contactFn,common,pairTotal_common,branchHigh]
    congr 1
    funext i
    simp only [high,traceLevels,Nat.cast_one,one_mul]
  rw [contactAt,h,branch_high]
  norm_num

def mark (K : Type) [Field K] [NumberField K] : Profile (Aut K) :=
  fun _ u => orderAt (1/u)

theorem contactAt_mark (v : PPlace K p.val) :
    contactAt v (mark K) =
      Module.finrank ℚ K * Cprime p + disc p K / 2 * (12/5) := by
  have h : contactFn v (mark K) = branchLow (prism p) K (branches p K) := by
    funext u
    exact pairTotal_common v (low p u)
  rw [contactAt,h,branch_low]

theorem contactPrime_common (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    contactPrime (common K) p =
      Module.finrank ℚ K * Fixed.localContact p + disc p K / 2 * Fixed.S := by
  simp only [contactPrime,contactAt_common,← sum_mul,sum_weights,one_mul]

theorem contactPrime_mark (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    contactPrime (mark K) p = Module.finrank ℚ K * Cprime p + disc p K / 2 * (12/5) := by
  simp only [contactPrime,contactAt_mark,← sum_mul,sum_weights,one_mul]

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
theorem disc_sum :
    HasSum (fun p => disc p K) (Module.finrank ℚ K * fieldDisc K) := by
  have hd : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [fieldDisc,mul_div_cancel₀ _ hd]
  exact integer_sum (discr K)

theorem contact_sum :
    HasSum (contactPrime (common K))
      (Module.finrank ℚ K * (∑' p, Fixed.localContact p) +
        Module.finrank ℚ K * fieldDisc K / 2 * Fixed.S) := by
  rw [funext (contactPrime_common K)]
  exact (Fixed.all_contacts.summable.hasSum.mul_left _).add (((disc_sum K).div_const 2).mul_right _)

theorem contact_mark_sum :
    HasSum (contactPrime (mark K))
      (Module.finrank ℚ K * Profile366.contact + Module.finrank ℚ K * fieldDisc K / 2 * (12/5)) := by
  rw [funext (contactPrime_mark K)]
  exact (allContact.mul_left _).add (((disc_sum K).div_const 2).mul_right _)

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.pairTotal_common
#print axioms Global366.SlotEnergy.contactAt_common
#print axioms Global366.SlotEnergy.contactAt_mark
#print axioms Global366.SlotEnergy.contact_sum
#print axioms Global366.SlotEnergy.contact_mark_sum
