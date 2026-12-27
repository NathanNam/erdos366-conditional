import Bridge366

/-! Interchanging two adjacent readings leaves the total normalized
depth unchanged. A simultaneous optimizer and a single Teichmüller
coefficient suffice for each direction of the exchange. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {p : Nat.Primes} (F : Fontaine p)

def ReadMin (H : Col F → Prop) (r : Col F → ℂ_[p]) (a : ℝ) : Prop :=
  (∃ X, H X ∧ VExact p.val (r X) a) ∧ ∀ X, H X → VBound p.val (r X) a

variable (S : Submodule F.A (Col F)) (r q : Col F → ℂ_[p])
variable {i j : ℕ} {a b c d k : ℝ}

private theorem simultaneousMin (hr : IsRead F S i r) (hq : IsRead F S j q)
    (ha : ReadMin F (· ∈ S) r a) (hb : ReadMin F (· ∈ S) q b) :
    ∃ Z ∈ S, VExact p.val (r Z) a ∧ VExact p.val (q Z) b := by
  obtain ⟨X,hX,hx⟩ := ha.1
  obtain ⟨Y,hY,hy⟩ := hb.1
  by_cases h : VExact p.val (q X) b
  · exact ⟨X,hX,hx,h⟩
  by_cases h' : VExact p.val (r Y) a
  · exact ⟨Y,hY,h',hy⟩
  have h1 : ‖r Y‖ < ‖r X‖ := by
    rw [hx]
    exact lt_of_le_of_ne (ha.2 Y hY) h'
  have h2 : ‖q X‖ < ‖q Y‖ := by
    rw [hy]
    exact lt_of_le_of_ne (hb.2 X hX) h
  refine ⟨X+Y,S.add_mem hX hY,?_,?_⟩
  · rw [hr.1 X hX Y hY,VExact,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne',
      max_eq_left h1.le]
    exact hx
  · rw [hq.1 X hX Y hY,VExact,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne,
      max_eq_right h2.le]
    exact hy

/-- Cancel the second reading by adding B • Z to its constrained
optimizer. Since B is Teichmüller, its depth rescales exactly. -/
private theorem exchangeBound (hr : IsRead F S i r) (hq : IsRead F S j q)
    (hk : (p.val:ℝ)^i = k * (p.val:ℝ)^j)
    (hb : ReadMin F (· ∈ S) q b)
    (hc : ReadMin F (fun X => X ∈ S ∧ q X = 0) r c)
    (hd : ReadMin F (fun X => X ∈ S ∧ r X = 0) q d)
    {Z : Col F} (hz : Z ∈ S) (hR : VExact p.val (r Z) a) (hQ : VExact p.val (q Z) b) :
    c ≤ k*(d-b)+a := by
  obtain ⟨Y,⟨hy,hry⟩,hqy⟩ := hd.1
  have he := (hqy.div hQ).neg
  let B := F.br j (-(q Y/q Z))
  have hB : F.atShift j B = -(q Y/q Z) :=
    F.br_spec j (small he.bound (sub_nonneg.mpr (hqy.bound_iff.mp (hb.2 Y hy))))
  have hBi := scale_exact F j i (F.br_mem j (-(q Y/q Z))) hk
    (show VExact p.val (F.atShift j B) (d-b) by rwa [hB])
  have hs := S.smul_mem B hz
  have h0 : q (Y+B • Z) = 0 := by
    rw [hq.1 Y hy _ hs,hq.2 B Z hz,hB,neg_mul,div_mul_cancel₀ _ hQ.ne,add_neg_cancel]
  have v := hc.2 _ ⟨S.add_mem hy hs,h0⟩
  rw [hr.1 Y hy _ hs,hr.2 B Z hz,hry,zero_add] at v
  exact (hBi.mul hR).bound_iff.mp v

/-- The exchange rule for arbitrary slots. Distinctness of the
slots is only needed to construct restricted nonzero witnesses. -/
theorem swapAny (hr : IsRead F S i r) (hq : IsRead F S j q)
    (ha : ReadMin F (· ∈ S) r a) (hb : ReadMin F (· ∈ S) q b)
    (hc : ReadMin F (fun X => X ∈ S ∧ q X = 0) r c)
    (hd : ReadMin F (fun X => X ∈ S ∧ r X = 0) q d) :
    a/(p.val:ℝ)^i + d/(p.val:ℝ)^j = b/(p.val:ℝ)^j + c/(p.val:ℝ)^i := by
  obtain ⟨Z,hz,hR,hQ⟩ := simultaneousMin F S r q hr hq ha hb
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have hi : 0 < (p.val:ℝ)^i := pow_pos hp i
  have hj : 0 < (p.val:ℝ)^j := pow_pos hp j
  have h₁ := exchangeBound F S r q hr hq (div_mul_cancel₀ _ hj.ne').symm hb hc hd hz hR hQ
  have h₂ := exchangeBound F S q r hq hr (div_mul_cancel₀ _ hi.ne').symm ha hd hc hz hQ hR
  field_simp at h₁ h₂ ⊢
  linarith

theorem swap (hr : IsRead F S 0 r) (hq : IsRead F S 1 q)
    (ha : ReadMin F (· ∈ S) r a) (hb : ReadMin F (· ∈ S) q b)
    (hc : ReadMin F (fun X => X ∈ S ∧ q X = 0) r c)
    (hd : ReadMin F (fun X => X ∈ S ∧ r X = 0) q d) :
    a+d/p.val = b/p.val+c := by
  simpa using swapAny F S r q hr hq ha hb hc hd

end
end Global366
#print axioms Global366.swapAny
#print axioms Global366.swap
