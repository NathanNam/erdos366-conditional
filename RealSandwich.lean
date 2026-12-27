import ChangeCombined

/-! Rational changes of shift. Before taking infima, we transport each
nonzero output in each direction, with exactly controlled valuation loss.
The kernel and the chosen row are arbitrary. -/
namespace Global366.RealLocal
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Matrix Finset Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d : ℕ} {q t : ℚ} {U V : F.A}

/-- A column map multiplying the numerators by R and the normalized outputs
by D transports every valuation, including when the active layer is positive. -/
theorem transfer {ι : Type} {m : ℕ} (B C : Rows F ι m)
    (hs : ∀ j, C.slot j = B.slot j) (D R : F.A) (e : ℕ → ℝ)
    (he : ∀ j, VExact p.val (F.atShift j D) (e j))
    (hd : ∀ j, D * C.den j = R * B.den j)
    (hm : ∀ u, ∃ v, ∀ j, dot (C.row j) v = R * dot (B.row j) u)
    (k : ι → ℕ) (i : ι) {x : ℝ} (hx : x ∈ B.values k i) :
    x + e (B.slot i) ∈ C.values k i := by
  obtain ⟨u,hu,hn,rfl⟩ := hx
  obtain ⟨v,hv⟩ := hm u
  have hp (j) : C.pt j = B.pt j := by rw [Rows.pt,Rows.pt,hs]
  have hker : v ∈ C.ker k := by
    intro j
    rw [hv,hp]
    exact dvd_mul_of_dvd_right (hu j) _
  have hread : C.read i (k i) v = F.atShift (B.slot i) D * B.read i (k i) u := by
    obtain ⟨z,hz⟩ := hu i
    have h' : dot (C.row i) v = (C.pt i).ξ^(k i)*(R*z) := by
      rw [hv,hz,hp,mul_left_comm]
    have hne := C.hn i
    rw [hs] at hne
    rw [C.read_at h', B.read_at hz, hs, ← mul_div_assoc, div_eq_div_iff hne (B.hn i)]
    rw [← map_mul, ← map_mul, ← map_mul, mul_right_comm, mul_right_comm D z, hd]
  have h := (he (B.slot i)).mul (VExact.of_log (p:=p.val) hn)
  refine ⟨v,hker,by rw [hread]; exact h.ne,?_⟩
  rw [hread,add_comm]
  exact h.log_eq

variable (X : Model F s Q d) (hU : RationalShift F q U) (hV : RationalShift F t V) (n : ℕ)

include hU hV in
theorem quotient (hqt : (q:ℝ) ≤ (t:ℝ)) :
    ∃ Z : F.A, V = U * Z ∧ ∀ j, VExact p.val (F.atShift j Z)
      ((p.val:ℝ)^j * ((t:ℝ)-q) / 2) := by
  have hn : ‖F.atShift 0 V‖ ≤ ‖F.atShift 0 U‖ := by
    rw [hU.2 0]
    exact (hV.2 0).bound.mono (by simp only [pow_zero,one_mul]; linarith)
  rw [F.atShift_T 0 hV.1,F.atShift_T 0 hU.1,pow_zero,pow_one,pow_one] at hn
  obtain ⟨Z,hz⟩ := F.T_dvd hU.1 hV.1 hn
  refine ⟨Z,hz,fun j => ?_⟩
  have h := (hV.2 j).div (hU.2 j)
  rw [hz,map_mul,mul_comm,mul_div_cancel_right₀ _ (hU.2 j).ne] at h
  convert h using 1
  ring

theorem column_scale {Z : F.A} (hz : V = U * Z) (i : Fin 8 × Fin (n+1)) (l : Fin (n+1)) :
    (modelRows X hV n).row i l = (Z^2)^l.val * (modelRows X hU n).row i l := by
  let T := X.T i.1
  change entry n i.2.val l.val (T.a*V^2) T.b (T.c*V^2) T.d =
    (Z^2)^l.val * entry n i.2.val l.val (T.a*U^2) T.b (T.c*U^2) T.d
  rw [← entry_scale_col,hz,mul_pow,← mul_assoc,← mul_assoc]
  rw [mul_comm _ (Z^2),mul_comm (T.c * U^2) (Z^2)]

/-- Both inclusions of attained valuations, with the same cost in each direction. -/
theorem sandwich_mem (k : Fin 8 × Fin (n+1) → ℕ) (i : Fin 8 × Fin (n+1))
    (hqt : (q:ℝ) ≤ (t:ℝ)) :
    (∀ x ∈ (modelRows X hU n).values k i, x + (n:ℝ) * (p.val:ℝ)^i.1.val * ((t:ℝ)-q)/2 ∈
      (modelRows X hV n).values k i) ∧
    (∀ x ∈ (modelRows X hV n).values k i, x + (n:ℝ) * (p.val:ℝ)^i.1.val * ((t:ℝ)-q)/2 ∈
      (modelRows X hU n).values k i) := by
  obtain ⟨Z,hz,hZ⟩ := quotient hU hV hqt
  let e := fun j : ℕ => (n:ℝ) * (p.val:ℝ)^j * ((t:ℝ)-q)/2
  have he (j : ℕ) : VExact p.val (F.atShift j (Z^n)) (e j) := by
    rw [map_pow]
    convert (hZ j).pow n using 1
    dsimp [e]
    ring
  have hd (j : Fin 8 × Fin (n+1)) :
      (modelRows X hV n).den j = Z^n * (modelRows X hU n).den j := by
    change (X.V j.1 * V)^n = Z^n * (X.V j.1 * U)^n
    rw [hz,← mul_assoc,mul_pow,mul_comm]
  constructor
  · intro x hx
    refine transfer (modelRows X hU n) (modelRows X hV n) (fun _ => rfl)
      (Z^n) ((Z^n)^2) e he ?_ ?_ k i hx
    · intro j
      rw [hd,sq,mul_assoc]
    · intro u
      refine ⟨fun l => (Z^2)^(n-l.val) * u l, fun j => ?_⟩
      simp only [dot,mul_sum]
      apply sum_congr rfl
      intro l _
      rw [column_scale X hU hV n hz]
      have hp : (Z^2)^l.val * (Z^2)^(n-l.val) = (Z^n)^2 := by
        rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ l.isLt),← pow_mul,← pow_mul,
          Nat.mul_comm]
      rw [← hp]
      ring
  · intro x hx
    refine transfer (modelRows X hV n) (modelRows X hU n) (fun _ => rfl)
      (Z^n) 1 e he ?_ ?_ k i hx
    · intro j
      rw [one_mul,hd]
    · intro u
      refine ⟨fun l => (Z^2)^l.val * u l, fun j => ?_⟩
      rw [one_mul]
      apply sum_congr rfl
      intro l _
      rw [column_scale X hU hV n hz]
      ring

theorem sandwich (k : Fin 8 × Fin (n+1) → ℕ) (i : Fin 8 × Fin (n+1))
    (hu : IsLeast ((modelRows X hU n).values k i) (sInf ((modelRows X hU n).values k i)))
    (hv : IsLeast ((modelRows X hV n).values k i) (sInf ((modelRows X hV n).values k i))) :
    |sInf ((modelRows X hU n).values k i) - sInf ((modelRows X hV n).values k i)| ≤
      (n:ℝ) * (p.val:ℝ)^i.1.val * |(q:ℝ)-t|/2 := by
  rw [abs_sub_le_iff]
  rcases le_total (q:ℝ) (t:ℝ) with h|h
  · obtain ⟨h₁,h₂⟩ := sandwich_mem X hU hV n k i h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨sub_le_iff_le_add'.mpr (hu.2 (h₂ _ hv.1)), sub_le_iff_le_add'.mpr (hv.2 (h₁ _ hu.1))⟩
  · obtain ⟨h₁,h₂⟩ := sandwich_mem X hV hU n k i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ⟨sub_le_iff_le_add'.mpr (hu.2 (h₁ _ hv.1)), sub_le_iff_le_add'.mpr (hv.2 (h₂ _ hu.1))⟩

theorem discounted_sandwich (k : Fin 8 × Fin (n+1) → ℕ) (i : Fin 8 × Fin (n+1))
    (hu : IsLeast ((modelRows X hU n).values k i) (sInf ((modelRows X hU n).values k i)))
    (hv : IsLeast ((modelRows X hV n).values k i) (sInf ((modelRows X hV n).values k i))) :
    |(modelRows X hU n).discount i * sInf ((modelRows X hU n).values k i) -
      (modelRows X hV n).discount i * sInf ((modelRows X hV n).values k i)| ≤
      (n:ℝ) * |(q:ℝ)-t|/2 := by
  let c := (p.val:ℝ)^i.1.val
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have hc : 0 < c := pow_pos hp _
  change |1/c * sInf ((modelRows X hU n).values k i) -
    1/c * sInf ((modelRows X hV n).values k i)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1/c), one_div,
    ← div_eq_inv_mul, div_le_iff₀ hc]
  exact (sandwich X hU hV n k i hu hv).trans_eq (by dsimp only [c]; ring)

end
end Global366.RealLocal
#print axioms Global366.RealLocal.transfer
#print axioms Global366.RealLocal.quotient
#print axioms Global366.RealLocal.column_scale
#print axioms Global366.RealLocal.sandwich_mem
#print axioms Global366.RealLocal.sandwich
#print axioms Global366.RealLocal.discounted_sandwich
