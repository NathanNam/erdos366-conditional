import Transport

/-! Successive kernel restrictions at neighbouring frequencies. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

def K (s : ℂ_[p]) (Y : F.A × F.A) : Prop :=
  first F j 1 s Y = 0 ∧ second F j 1 s Y = 0

theorem up : (p.val:ℝ)^(j+1) = (p.val:ℝ) * (p.val:ℝ)^j := pow_succ' _ _

theorem down : (p.val:ℝ)^j = (1/(p.val:ℝ)) * (p.val:ℝ)^(j+1) := by
  have e := pgt p
  rw [pow_succ]
  field_simp

theorem prev_lt (p : Nat.Primes) : 1/(p.val:ℝ) < 1 := by
  have e := pgt p
  rw [div_lt_iff₀ (by linarith : 0 < (p.val:ℝ))]
  linarith

theorem next {Y : F.A × F.A} (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (h : K F j s Y) :
    VBound p.val (first F (j+1) 1 s Y) (min 1 (c + min 1 (p.val*d))) := by
  have hu := small hs hc
  have e := pgt p
  obtain ⟨Z,hZ,_⟩ := split_first F j hu h.1
  rw [elsewhere F j (j+1) hZ]
  have hx := (contact F j (j+1) (up (p:=p) j) e.ne').bound
  rw [min_eq_left e.le] at hx
  exact Pivot93.forward (v:=Fontaine93.depth p) e.le hc hs
    (moved F j _ (up j) hc hs)
    (transport F j _ (up j) e.ne' (kernel F j hu hd h.1 h.2)) hx (lo F _ Z)

theorem prev {Y : F.A × F.A} (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (h : K F (j+1) s Y) :
    VBound p.val (first F j 1 s Y) (min 1 (c+d)/p.val) := by
  have hu := small hs hc
  have e := prev_lt p
  obtain ⟨Z,hZ,_⟩ := split_first F (j+1) hu h.1
  rw [elsewhere F (j+1) j hZ]
  have hx := (contact F (j+1) j (down (p:=p) j) e.ne).bound
  rw [min_eq_right e.le] at hx
  have hb := moved F (j+1) j (down j) hc hs
  have hy := transport F (j+1) j (down j) e.ne (kernel F _ hu hd h.1 h.2)
  rw [one_div, inv_mul_eq_div] at hb
  rw [one_div, inv_mul_eq_div, ← one_div] at hy
  exact Pivot93.backward (v:=Fontaine93.depth p) (pgt p) hc hs hb hy hx (lo F j Z)

theorem fourth {Y : F.A × F.A} (hp : p.val = 2) (hs : ‖s‖ ≤ 1)
    (hd : Loss F s d) (he : d ≤ 1) (h : K F j s Y)
    (hk : first F (j+1) 1 s Y = 0) :
    VBound p.val (second F (j+1) 1 s Y) 0 := by
  obtain ⟨Z,_,hz⟩ := split_first F (j+1) hs hk
  rw [hz]
  have hy := transport F j _ (up j) (pgt p).ne' (kernel F _ hs hd h.1 h.2)
  have hpr : (p.val:ℝ) = 2 := by exact_mod_cast hp
  rw [hpr] at hy
  exact Pivot93.fourth_reading (v:=Fontaine93.depth p) hd.1 he (lo F _ Z) hd.2.1 hy

/-- The fourth output of the 1,2,1 word after reading the middle
double slot and the preceding simple slot. -/
theorem last {Y : F.A × F.A} (hp : p.val = 2)
    (hc : 0 ≤ c) (hs : VBound p.val s c)
    (hd : Loss F s d) (he : d ≤ 1) (h : K F (j+1) s Y)
    (hk : first F j 1 s Y = 0) :
    VBound p.val (first F (j+2) 1 s Y) (Pivot93.lastBound c d) := by
  have hu := small hs hc
  have e := prev_lt p
  have ep := pgt p
  have hpr : (p.val:ℝ) = 2 := by exact_mod_cast hp
  obtain ⟨Z,hZ,_⟩ := split_first F (j+1) hu h.1
  have hy := kernel F (j+1) hu hd h.1 h.2
  have hx := contact F (j+1) j (down (p:=p) j) e.ne
  rw [min_eq_right e.le, hpr] at hx
  have hb := moved F (j+1) j (down j) hc hs
  have hy0 := transport F (j+1) j (down j) e.ne hy
  rw [one_div, inv_mul_eq_div, hpr] at hb
  rw [one_div, inv_mul_eq_div, ← one_div, hpr] at hy0
  rw [elsewhere F (j+1) j hZ] at hk
  have hz : VBound p.val (F.atShift j Z) (max 0 ((c+d-1)/2)) :=
    Pivot93.backward_kernel (v:=Fontaine93.depth p) hc he hs hb hy0
      (Fontaine93.exactDepth hx) (lo F j Z) hk
  have h4 : (p.val:ℝ)^(j+2) = 4 * (p.val:ℝ)^j := by rw [pow_add,hpr]; ring
  have hz2 := transport F j (j+2) h4 (by norm_num) hz
  rw [elsewhere F (j+1) (j+2) hZ]
  have hb2 := moved F (j+1) (j+2) (up (j+1)) hc hs
  have hy2 := transport F (j+1) (j+2) (up (j+1)) ep.ne' hy
  have hx2 := (contact F (j+1) (j+2) (up (j+1)) ep.ne').bound
  rw [min_eq_left ep.le] at hx2
  rw [hpr] at hb2 hy2
  exact Pivot93.last_reading (v:=Fontaine93.depth p) hc hs hb2 hy2 hx2 hz2

end
end Read366
#print axioms Read366.next
#print axioms Read366.prev
#print axioms Read366.fourth
#print axioms Read366.last
