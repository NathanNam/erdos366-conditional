import Absolute
import Bands

/-! Shifted words. The slots are read in increasing order. Within a
double slot both columns obey all earlier kernels, and the second column
also lies in the kernel of the first reading at its own slot. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Read366 TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {p : Nat.Primes} (F : Fontaine p)

section Words
variable (s : ℂ_[p]) (U : F.A)

def JSingle (j : ℕ) (H : Col F → Prop) (a : ℝ) : Prop :=
  ∃ X z, H X ∧ Represents F j U s X z ∧ VExact p.val (fst z) a

def JDouble (j : ℕ) (H : Col F → Prop) (a : ℝ) : Prop :=
  ∃ X Y z y, H X ∧ H Y ∧ Represents F j U s X z ∧ Represents F j U s Y y ∧
    fst y = 0 ∧ VExact p.val (fst z * (-snd y)) a

def K1 (j : ℕ) (X : Col F) : Prop := first F j (U^2) s X = 0
def K2 (j : ℕ) (X : Col F) : Prop :=
  K1 F s U j X ∧ second F j (U^2) s X = 0

def J1 (a : ℝ) := JSingle F s U 0 (fun _ => True) a
def J2 (a : ℝ) := JDouble F s U 0 (fun _ => True) a

def J21 (a : ℝ) : Prop :=
  ∃ u v, J2 F s U u ∧ JSingle F s U 1 (K2 F s U 0) v ∧ a = u + v/p.val

def J22 (a : ℝ) : Prop :=
  ∃ u v, J2 F s U u ∧ JDouble F s U 1 (K2 F s U 0) v ∧ a = u + v/p.val

def J12 (a : ℝ) : Prop :=
  ∃ u v, J1 F s U u ∧ JDouble F s U 1 (K1 F s U 0) v ∧ a = u + v/p.val

def J121 (a : ℝ) : Prop :=
  ∃ u v b, J1 F s U u ∧ JDouble F s U 1 (K1 F s U 0) v ∧
    JSingle F s U 2 (fun X => K1 F s U 0 X ∧ K2 F s U 1 X) b ∧
    a = u + v/p.val + b/p.val^2

end Words

variable {s : ℂ_[p]} {U : F.A} {j : ℕ} {X : Col F} {z : DualNumber ℂ_[p]}
variable {w r t x a : ℝ} {g h : ℝ → ℝ}

theorem K1_iff (hu : F.atShift j U ≠ 0) (hz : Represents F j U s X z) :
    K1 F s U j X ↔ fst z = 0 := by
  unfold K1 first
  unfold Represents at hz
  rw [← hz,fst_mul,F.fst_dual,← Fontaine.atShift_apply,mul_eq_zero]
  exact or_iff_right hu

theorem K2_iff (hu : F.atShift j U ≠ 0) (hz : Represents F j U s X z) :
    K2 F s U j X ↔ z = 0 := by
  rw [K2,K1_iff F hu hz]
  constructor
  · rintro ⟨h1,h2⟩
    rw [(restored F j hz hz h1).2.2] at h2
    exact TrivSqZeroExt.ext h1 (neg_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hu))
  · intro h
    have h1 : fst z = 0 := by rw [h];rfl
    exact ⟨h1,by rw [(restored F j hz hz h1).2.2,h];simp⟩

theorem shifted_depth (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2)) (j : ℕ) :
    VExact p.val (F.atShift j U) (((p.val:ℝ)^j*x)/2) := by
  rw [mul_div_assoc]
  exact scale_exact F 0 j ht (by rw [pow_zero,mul_one]) hu

theorem single_shifted {H : Col F → Prop} (hi : Isolated F s g h)
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2))
    (ha : JSingle F s U j H a) : g ((p.val:ℝ)^j*x) ≤ a := by
  obtain ⟨X,z,_,hz,hv⟩ := ha
  exact hv.bound_iff.mp (hi.2.2 j _ U ht (shifted_depth F ht hu j) X z hz).1

theorem double_shifted {H : Col F → Prop} (hi : Isolated F s g h)
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (x/2))
    (ha : JDouble F s U j H a) : h ((p.val:ℝ)^j*x) ≤ a := by
  obtain ⟨X,Y,z,y,_,_,hz,hy,h0,hv⟩ := ha
  exact hv.bound_iff.mp ((hi.2.2 j _ U ht (shifted_depth F ht hu j) X z hz).2 Y y hy h0)

theorem bound1 (hi : Isolated F s g h) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (ha : J1 F s U a) :
    g (w/r) ≤ a := by simpa using single_shifted F hi ht hu ha

theorem bound2 (hi : Isolated F s g h) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (ha : J2 F s U a) :
    B2 h w r ≤ a := by simpa [B2] using double_shifted F hi ht hu ha

theorem ternary_bounds (hp : p.val=3) (hi : Isolated F s g h)
    (ht : U ∈ F.T) (hu : VExact p.val (F.atShift 0 U) (w/r/2)) :
    (J21 F s U a → B21 3 g h w 0 r ≤ a) ∧ (J12 F s U a → B12 g h w r ≤ a) := by
  constructor
  · rintro ⟨u,v,hu',hv,rfl⟩
    have e := add_le_add (bound2 F hi ht hu hu')
      (div_le_div_of_nonneg_right (single_shifted F hi ht hu hv)
        (Nat.cast_nonneg (α:=ℝ) p.val))
    simpa [B21,B2,hp] using e
  · rintro ⟨u,v,hu',hv,rfl⟩
    have e := add_le_add (bound1 F hi ht hu hu')
      (div_le_div_of_nonneg_right (double_shifted F hi ht hu hv)
        (Nat.cast_nonneg (α:=ℝ) p.val))
    simpa [B12,hp] using e

theorem bound21_three (hp : p.val=3) (hi : Isolated F s g h) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (ha : J21 F s U a) :
    B21 3 g h w 0 r ≤ a :=
  (ternary_bounds F hp hi ht hu).1 ha

theorem bound12 (hp : p.val=3) (hi : Isolated F s g h) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (ha : J12 F s U a) :
    B12 g h w r ≤ a :=
  (ternary_bounds F hp hi ht hu).2 ha

/-- The binary gain is used once on slot one, never on slot two. -/
theorem binary_gain (hp : p.val=2) (hi : Isolated F s g h)
    (he : Extra F s g h w t) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (hr : r ∈ Set.Icc (1/2:ℝ) 1)
    (hk : K1 F s U 0 X) (hz : Represents F 1 U s X z) :
    VBound p.val (fst z) (g (2*(w/r))+t) ∧
      ∀ Y y, Represents F 1 U s Y y → fst y = 0 →
        VBound p.val (fst z * (-snd y)) (h (2*(w/r))+t) := by
  rcases he with rfl|⟨_,_,e⟩
  · have e := hi.2.2 1 _ U ht (shifted_depth F ht hu 1) X z hz
    simpa only [pow_one,show (p.val:ℝ)=2 by exact_mod_cast hp,add_zero] using e
  · have hr0 : 0<r := by linarith [hr.1]
    have hl : 1 ≤ 1/r := (le_div_iff₀ hr0).mpr (by linarith [hr.2])
    have hh : 1/r ≤ 2 := (div_le_iff₀ hr0).mpr (by linarith [hr.1])
    have eu : VExact p.val (F.atShift 0 U) (w*(1/r)/2) := by rwa [mul_one_div]
    simpa only [mul_one_div] using e _ hl hh U ht eu X z hk hz

theorem bound21 (hp : p.val=2) (hi : Isolated F s g h)
    (he : Extra F s g h w t) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (hr : r ∈ Set.Icc (1/2:ℝ) 1)
    (ha : J21 F s U a) : B21 2 g h w t r ≤ a := by
  obtain ⟨u,v,hu',⟨X,z,hk,hz,hv⟩,rfl⟩ := ha
  have e := hv.bound_iff.mp (binary_gain F hp hi he ht hu hr hk.1 hz).1
  rw [B21,show (p.val:ℝ)=2 by exact_mod_cast hp]
  exact add_le_add (bound2 F hi ht hu hu') (div_le_div_of_nonneg_right e (by norm_num))

theorem bound22 (hp : p.val=2) (hi : Isolated F s g h)
    (he : Extra F s g h w t) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (hr : r ∈ Set.Icc (1/2:ℝ) 1)
    (ha : J22 F s U a) : B22 h w t r ≤ a := by
  obtain ⟨u,v,hu',⟨X,Y,z,y,hk,_,hz,hy,h0,hv⟩,rfl⟩ := ha
  have e := hv.bound_iff.mp ((binary_gain F hp hi he ht hu hr hk.1 hz).2 Y y hy h0)
  rw [B22,show (p.val:ℝ)=2 by exact_mod_cast hp]
  exact add_le_add (bound2 F hi ht hu hu') (div_le_div_of_nonneg_right e (by norm_num))

theorem bound121 (hp : p.val=2) (hi : Isolated F s g h)
    (he : Extra F s g h w t) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (w/r/2)) (hr : r ∈ Set.Icc (1/2:ℝ) 1)
    (ha : J121 F s U a) : B121 g h w t r ≤ a := by
  obtain ⟨u,v,b,hu',⟨X,Y,z,y,hk,_,hz,hy,h0,hv⟩,hb,rfl⟩ := ha
  have e := hv.bound_iff.mp ((binary_gain F hp hi he ht hu hr hk hz).2 Y y hy h0)
  have h2 := single_shifted F hi ht hu hb
  rw [B121,show (p.val:ℝ)=2 by exact_mod_cast hp,show (2:ℝ)^2=4 by norm_num] at *
  exact add_le_add (add_le_add (bound1 F hi ht hu hu')
    (div_le_div_of_nonneg_right e (by norm_num))) (div_le_div_of_nonneg_right h2 (by norm_num))

end
end Global366
#print axioms Global366.K1_iff
#print axioms Global366.K2_iff
#print axioms Global366.shifted_depth
#print axioms Global366.binary_gain
#print axioms Global366.bound1
#print axioms Global366.bound2
#print axioms Global366.bound21
#print axioms Global366.bound22
#print axioms Global366.bound121
#print axioms Global366.bound21_three
#print axioms Global366.bound12
