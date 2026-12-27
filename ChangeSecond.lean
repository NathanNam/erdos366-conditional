import ChangeBridgeDefs

/-! The pivot at a given row in a full list has exactly the same
attainable values in the two finite local calculations. -/
namespace Global366.Change
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {s : Fin 8 → ℂ_[p]} {Q : Fin 8 → Quad ℚ[X]}
  {d n : ℕ} {q : ℚ} {U : F.A} (X : Model F s Q d) (hU : RationalShift F q U)

private def beforeTail (a k : Fin 8 → ℕ) (r : Fin 8 × Fin (n+1)) :=
  r.2.val * a r.1 + k r.1

private theorem tail_step (B : Rows F (Fin 8 × Fin (n+1)) (n+1))
    (a k : Fin 8 → ℕ) (i : Fin 8) (l : Fin (n+1)) (v : Fin (n+1) → F.A) :
    v ∈ B.ker (tailCount a k i l.val) ↔ v ∈ B.ker (beforeTail a k) ∧
      ∀ j : Fin (n+1), j < l → B.read (i,j) (j.val * a i + k i) v = 0 := by
  constructor
  · intro h
    have hg : v ∈ B.ker (beforeTail a k) :=
      fun r => (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (h r)
    refine ⟨hg,fun j hj => (B.read_zero hg (i,j)).mpr ?_⟩
    simpa [tailCount,beforeTail,show j.val < l.val from hj] using h (i,j)
  · rintro ⟨h,hz⟩ ⟨b,j⟩
    by_cases hh : b = i ∧ j.val < l.val
    · obtain ⟨rfl,hj⟩ := hh
      simpa [tailCount,beforeTail,hj] using (B.read_zero h (b,j)).mp (hz j hj)
    · simpa only [tailCount,beforeTail,ite_eq_right hh,add_zero] using h (b,j)

private theorem dot_tail (u : ℕ → F.A) (i : Fin 8) (j : Fin (n+1)) :
    dot ((modelRows X hU n).row (i,j)) (fun l => u l.val) =
      applyRow n (mat n (shifted F X.T U i)) j.val u :=
  Fin.sum_univ_eq_sum_range (fun t => mat n (shifted F X.T U i) j.val t * u t) _

private theorem ker_tail (a k : Fin 8 → ℕ) (u : ℕ → F.A) :
    (fun l => u l.val) ∈ (modelRows X hU n).ker (beforeTail a k) ↔
      fullKernel (points F 8) n (shifted F X.T U) a k u := by
  constructor
  · intro h i j hj
    have hh := h (i,⟨j,Nat.lt_succ_iff.mpr hj⟩)
    rw [dot_tail] at hh
    exact hh
  · rintro h ⟨i,j⟩
    rw [dot_tail]
    exact h i j.val (Nat.lt_succ_iff.mp j.isLt)

private theorem read_tail (a k : Fin 8 → ℕ) (u : ℕ → F.A) (i : Fin 8)
    (j : Fin (n+1)) (y : F.A)
    (h : applyRow n (mat n (shifted F X.T U i)) j.val u =
      (points F 8 i).ξ^(j.val * a i + k i)*y) :
    (modelRows X hU n).read (i,j) (j.val * a i + k i) (fun r => u r.val) =
      ((points F 8 i).θ (denominators F X.V U i)^n)⁻¹ * (points F 8 i).θ y := by
  have he := (dot_tail X hU u i j).trans h
  rw [(modelRows X hU n).read_at (i := (i,j)) (j := j.val * a i + k i) (x := y)
    (u := fun r => u r.val) he]
  change (points F 8 i).θ y / (points F 8 i).θ ((denominators F X.V U i)^n) = _
  rw [map_pow,div_eq_mul_inv,mul_comm]

theorem tail_values (a k : Fin 8 → ℕ) (i : Fin 8) (l : Fin (n+1)) :
    (modelRows X hU n).values (tailCount a k i l.val) (i,l) =
    originalTailValues (points F 8) (denominators F X.V U) n (shifted F X.T U) a k i l := by
  have hl : tailCount a k i l.val (i,l) = l.val * a i + k i := by simp [tailCount]
  ext x
  simp only [Rows.values,Set.mem_ofPred_eq,hl,tail_step]
  constructor
  · rintro ⟨v,⟨hv,hz⟩,hn,hx⟩
    let u : ℕ → F.A := fun t => if h : t < n+1 then v ⟨t,h⟩ else 0
    have hu : (fun r : Fin (n+1) => u r.val) = v := by
      funext r
      simp only [u,dite_eq_left r.isLt]
    have hh := (ker_tail X hU (n:=n) a k u).mp (by rw [hu]; exact hv)
    choose y hy using fun j : Fin (n+1) => hh i j.val (Nat.lt_succ_iff.mp j.isLt)
    have he (j : Fin (n+1)) := read_tail X hU a k u i j (y j) (hy j)
    simp only [hu] at he
    exact ⟨u,hh,y,hy,fun j hj => (he j).symm.trans (hz j hj),by rw [← he]; exact hn,
      by rw [← he]; exact hx⟩
  · rintro ⟨u,hu,y,hy,hz,hn,hx⟩
    have he (j : Fin (n+1)) := read_tail X hU a k u i j (y j) (hy j)
    exact ⟨_,⟨(ker_tail X hU a k u).mpr hu,fun j hj => (he j).trans (hz j hj)⟩,
      by rw [he]; exact hn,by rw [he]; exact hx⟩

end
end Global366.Change
#print axioms Global366.Change.tail_values
