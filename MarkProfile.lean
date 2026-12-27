import Conditional366
namespace Profile366
noncomputable section
open Polynomial Real
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

/- The hexagonal identity below is adapted from the earlier SpectralBridge.lean. -/
/-- Squared archimedean norm of (1-U, ζ-ζ²U) for the hexagonal metric. -/
def archSq (ζ U : ℂ) : ℝ :=
  (‖1-U‖^2 + ‖ζ-ζ^2*U‖^2 + ‖(1-U)+(ζ-ζ^2*U)‖^2)/√3

theorem hex_identity (ζ U : ℂ) (hre : ζ.re = -1/2) (him : ζ.im^2 = 3/4) :
    archSq ζ U = √3 * (1+‖U‖^2) := by
  have hζ : ζ^2 = -1-ζ := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hre] <;> nlinarith
  have hn : ‖1-U‖^2 + ‖ζ-ζ^2*U‖^2 + ‖(1-U)+(ζ-ζ^2*U)‖^2 = 3*(1+‖U‖^2) := by
    rw [hζ]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.neg_re,Complex.neg_im,
      Complex.mul_re,Complex.mul_im,hre]
    have h : (ζ.im^2-3/4)*2*((1+U.re)^2+U.im^2) = 0 := by rw [him]; ring
    linarith only [h]
  unfold archSq
  rw [hn,div_eq_iff (by positivity : (√3:ℝ) ≠ 0)]
  nlinarith only [congrArg (fun x : ℝ => x*(1+‖U‖^2)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]


def hexRoot : ℂ := ⟨-1/2,√3/2⟩

theorem hexRoot_coords : hexRoot.re= -1/2 ∧ hexRoot.im^2=3/4 := by
  refine ⟨rfl,?_⟩
  change (√3/2:ℝ)^2=3/4
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def sixth (z : ℂ) := (X^6-C z : ℂ[X]).roots
theorem six (z : ℂ) : (sixth z).card=6 :=
  (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans natDegree_X_pow_sub_C

theorem lift_eq {z U : ℂ} (h : U ∈ sixth z) : U^6=z := by
  have hh := (mem_roots (monic_X_pow_sub_C z (by decide : 6≠0)).ne_zero).mp h
  simpa [IsRoot.def,sub_eq_zero] using hh

def notReal (ζ U : ℂ) : Prop :=
  (1-U)*conj (ζ-ζ^2*U) ≠ (ζ-ζ^2*U)*conj (1-U)

theorem all_nonreal {a b : ℕ} (ha : 36≤a) {z U ζ : ℂ}
    (hz : z ∈ (quartic a b).roots) (hu : U ∈ sixth z)
    (hre : ζ.re= -1/2) (him : ζ.im^2=3/4) : notReal ζ U := by
  have nn : ‖U‖≠1 := by
    intro h
    have hz1 : ‖z‖=1 := by rw [←lift_eq hu,norm_pow,h,one_pow]
    have co : ‖signed a b‖ = 64*(a:ℝ) := by unfold signed; split <;> simp
    have r := (mem_roots (monic a b).ne_zero).mp hz
    have eq : (z-1)*(z-9)^3=signed a b*z^3 := by simpa [quartic,IsRoot.def,sub_eq_zero] using r
    have h1 := (Weighted93.radius_of_root (norm_ne_zero_iff.mp (by rw [hz1];norm_num)) co eq).2.2
    rw [hz1] at h1
    linarith only [h1,show 36≤(a:ℝ) by exact_mod_cast ha]
  have zz : ζ^2= -1-ζ := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hre] <;> nlinarith
  have cc : conj ζ= -1-ζ := by
    apply Complex.ext <;> simp [hre]
    norm_num
  have dy : 2*ζ+1 ≠ 0 := by
    intro hy
    have := congrArg Complex.im hy
    norm_num [Complex.mul_im] at this
    nlinarith
  intro eq
  rw [zz,map_sub,map_mul,map_sub,map_neg,map_one,map_sub,map_one,cc] at eq
  have d : (2*ζ+1)*(U*conj U-1)=0 := by linear_combination eq
  have t := (mul_eq_zero.mp d).resolve_left dy
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,sub_eq_zero] at t
  have v : ‖U‖^2=1 := by exact_mod_cast t
  exact nn (by nlinarith [norm_nonneg U])

def markSum (ζ z : ℂ) := ((sixth z).map (fun U => log (archSq ζ U))).sum
def markHeight (a b : ℕ) (ζ : ℂ) := (((quartic a b).roots.map (markSum ζ)).sum)/24

theorem mark_sum (ζ z : ℂ) (hr : ζ.re= -1/2) (hi : ζ.im^2=3/4) :
    markSum ζ z = 6*(rootTerm z+log 3/2) := by
  have v (U : ℂ) (hu : U∈sixth z) : log (archSq ζ U) = rootTerm z + log 3/2 := by
    have h : ‖U‖^2=‖z‖^(1/3:ℝ) := by
      apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
      rw [←pow_mul,←lift_eq hu,←Real.rpow_mul_natCast (norm_nonneg _)]
      norm_num [norm_pow]
    unfold rootTerm
    rw [hex_identity ζ U hr hi,log_mul (by positivity) (by positivity),log_sqrt (by norm_num),h,add_comm]
  unfold markSum
  rw [Multiset.map_congr rfl v,Multiset.map_const',six,Multiset.sum_replicate,nsmul_eq_mul]
  norm_num

theorem mark_height (a b : ℕ) (ζ : ℂ) (hr : ζ.re= -1/2) (hi : ζ.im^2=3/4) :
    markHeight a b ζ = arch a b := by
  have h : (quartic a b).roots.card=4 :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (degree_four a b)
  unfold markHeight arch
  have f : markSum ζ = fun z => 6*(rootTerm z+log 3/2) := funext fun z => mark_sum ζ z hr hi
  rw [f,Multiset.sum_map_mul_left,Multiset.sum_map_add,Multiset.map_const',h,
    Multiset.sum_replicate,nsmul_eq_mul]
  push_cast
  ring

/-- Averaged, content-cancelled, local-lower-bound form for 24 constant
    marks. The local scores in this proposition are defined integrals. -/
def MarkComparison : Prop :=
  ∀ a b : ℕ, 36≤a → (a+1=b ∨ b+1=a) →
  ∀ ζ : ℂ, ζ.re= -1/2 → ζ.im^2=3/4 →
    (∀ z ∈ (quartic a b).roots, ∀ U ∈ sixth z, notReal ζ U) →
    ∀ w : Plan, mass/2*localSum a b w - contact/2 ≤
      mass/2*markHeight a b ζ + (Spectral93.C + Spectral93.Dplus)/2

theorem mark_iff : MarkComparison ↔ QuarticProfile := by
  constructor
  · intro h a b ha he w
    have u := hexRoot_coords
    have e := h a b ha he hexRoot u.1 u.2 (fun _ z _ hU => all_nonreal ha z hU u.1 u.2) w
    rwa [mark_height _ _ _ u.1 u.2] at e
  · intro h a b ha he ζ hr hi _ w
    rw [mark_height _ _ _ hr hi]
    exact h a b ha he w

theorem from_marks (h : MarkComparison) (scan : Weighted93.Scan) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) :=
  original (mark_iff.mp h) scan
end
end Profile366
#print Profile366.MarkComparison
#check Profile366.from_marks
#print axioms Profile366.all_nonreal
#print axioms Profile366.mark_height
#print axioms Profile366.mark_iff
#print axioms Profile366.from_marks
