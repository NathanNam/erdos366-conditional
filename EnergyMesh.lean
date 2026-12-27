import EnergyArchFixed
import EnergyWindowCore
import EnergyCommon

/-! Any finite positive mesh can carry values for the leaves and scalar
profiles. The first endpoint is the base of the contact band. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}

structure Mesh where
  N : ℕ
  z : ℕ → ℝ
  M : ℕ
  positive : 0 < z 0
  increasing : StrictMonoOn z (Set.Iic N)
  covers : z N ≤ z 0 * 2^M

namespace Mesh
variable (D : Mesh)
def Step {G : Type} (q : Profile G) := ArchGridProfile D.N D.z q
def A (q : Profile (Aut K)) := archGrid D.N D.z q
def C (q : Profile (Aut K)) := fullContact (D.z 0) D.M q
def value (q : Profile (Aut K)) :=
  D.A q + fieldDisc K/2 * R2 q + B q * R q / (Module.finrank ℚ K:ℝ) - D.C q

variable {D : Mesh} {G : Type} {q : Profile G}

theorem integrable (h : D.Step q) (g : G) (F : ℝ → ℝ) (hz : F 0 = 0) (k : ℕ) :
    IntegrableOn (fun t => F (q g t) / t^k) (Set.Ioi (0:ℝ)) := by
  let f (t : ℝ) := F (q g t) / t^k
  have ha (m : ℕ) (hm : m ≤ D.N) : D.z 0 ≤ D.z m :=
    D.increasing.monotoneOn (Nat.zero_le _) hm (Nat.zero_le _)
  have hi (m : ℕ) (hm : m ≤ D.N) : IntervalIntegrable f volume (D.z 0) (D.z m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he : D.z m < D.z (m+1) :=
        D.increasing (show m ≤ D.N by omega) hm (Nat.lt_succ_self m)
      apply (ih (by omega)).trans
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le he.le]
      have eq : Set.EqOn f (fun t => F (q g (D.z m)) / t^k) (Set.Ico (D.z m) (D.z (m+1))) :=
        fun t ht => by simp only [f,h.on_cell g m hm t ht]
      rw [integrableOn_congr_fun eq measurableSet_Ico]
      have hc : ContinuousOn (fun t : ℝ => F (q g (D.z m)) / t^k) (Set.Icc (D.z m) (D.z (m+1))) :=
        continuousOn_const.div (continuousOn_id.pow k) fun _ ht =>
          (pow_pos ((D.positive.trans_le (ha m (by omega))).trans_le ht.1) k).ne'
      exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hI := (intervalIntegrable_iff_integrableOn_Ico_of_le (ha D.N le_rfl)).mp (hi D.N le_rfl)
  refine (hI.integrable_indicator measurableSet_Ico).integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  by_cases hm : t ∈ Set.Ico (D.z 0) (D.z D.N)
  · exact Set.indicator_of_mem hm f
  · simp [Set.indicator_of_notMem hm,h.off_grid g t ht hm,hz]

theorem finite (h : D.Step q) : FiniteMass q := fun g => integrable h g (· ^ 2) (by norm_num) 2
theorem intR (h : D.Step q) (g : G) :
    IntegrableOn (fun t => (q g t:ℝ) / t^2) (Set.Ioi (0:ℝ)) := integrable h g id rfl 2
theorem intB (h : D.Step q) (g : G) :
    IntegrableOn (fun t => (q g t:ℝ) / t) (Set.Ioi (0:ℝ)) := by
  simpa only [id_eq,pow_one] using integrable h g id rfl 1

def traceMesh : Mesh :=
  ⟨191,unitGrid,8,by norm_num [unitGrid],
    fun _ _ _ _ h => by simp only [unitGrid]; exact_mod_cast Nat.succ_lt_succ h,
    by norm_num [unitGrid]⟩

theorem trace_value (hi : ∀ φ : K →+* ℂ, ¬ ComplexEmbedding.IsReal φ) :
    traceMesh.value (common K) = Module.finrank ℚ K * Fixed.WQ := by
  have he : traceMesh.z 0 = 1 := by norm_num [traceMesh,unitGrid]
  rw [value,C,he,show traceMesh.M = 8 from rfl,fullContact_eq]
  exact common_energy hi

end Mesh
end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.Mesh.finite
#print axioms Global366.SlotEnergy.Mesh.trace_value
