import BriefDilate

/-! Actual sums over the positive powers of all primes. The finite
support proof rules out the default value of a divergent tsum. -/
namespace Global366.Fixed
open Finset Real PrimeTrace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def localContact (p : Nat.Primes) : ℝ :=
  log p.val * ∑' k : ℕ, dilate (p.val^(k+1))

theorem dilation_series (p : Nat.Primes) :
    HasSum (fun k : ℕ => dilate (p.val^(k+1))) (∑ i ∈ (exps p.val).toFinset, dilate (p.val^i)) := by
  let S := (exps p.val).toFinset
  let T := S.image (fun i => i-1)
  have hs (i : ℕ) : i ∈ S ↔ 1 ≤ i ∧ p.val^i < 192 := by
    rw [List.mem_toFinset,mem_exps p.prop]
  have ht (k : ℕ) (hk : k ∉ T) : dilate (p.val^(k+1)) = 0 := by
    apply dilate_tail
    by_contra! h
    exact hk (mem_image.mpr ⟨k+1,(hs _).mpr ⟨by omega,h⟩,by simp⟩)
  have he : (∑ k ∈ T, dilate (p.val^(k+1))) = ∑ i ∈ S, dilate (p.val^i) := by
    have hinj : Set.InjOn (fun i : ℕ => i-1) (↑S : Set ℕ) := by
      intro i hi j hj hij
      have := (hs i).mp hi
      have := (hs j).mp hj
      change i-1 = j-1 at hij
      omega
    rw [sum_image hinj]
    exact sum_congr rfl (fun i hi => by rw [Nat.sub_add_cancel ((hs i).mp hi).1])
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero ht

theorem localContact_eq (p : Nat.Primes) :
    localContact p = ∑ i ∈ (exps p.val).toFinset,
        ∑ j ∈ (cells (p.val^i)).toFinset, cell (log p.val) (p.val^i) j := by
  rw [localContact,(dilation_series p).tsum_eq,mul_sum]
  apply sum_congr rfl
  intro i _
  exact dilate_formula _ (Nat.one_le_pow i p.val p.prop.pos) _

theorem all_contacts : HasSum localContact (cost (fun p => log p)) := by
  let P := primes.toFinset
  have hp (p : ℕ) : p ∈ P ↔ p < 192 ∧ p.Prime := by rw [List.mem_toFinset,mem_primes]
  let lift : {p // p ∈ P} → Nat.Primes := fun a => ⟨a.val, ((hp _).mp a.prop).2⟩
  let U := P.attach.image lift
  have hu (p : Nat.Primes) : p ∈ U ↔ p.val < 192 := by
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact ((hp _).mp q.prop).1
    · intro h
      exact mem_image.mpr ⟨⟨p.val,(hp _).mpr ⟨h,p.prop⟩⟩,mem_attach _ _,rfl⟩
  have ht (p : Nat.Primes) (h : p ∉ U) : localContact p = 0 := by
    rw [hu] at h
    rw [localContact_eq]
    apply sum_eq_zero
    intro i hi
    rw [List.mem_toFinset,mem_exps p.prop] at hi
    have hge : p.val^1 ≤ p.val^i := Nat.pow_le_pow_right p.prop.pos hi.1
    rw [pow_one] at hge
    omega
  have he : (∑ p ∈ U, localContact p) = cost (fun p => log p) := by
    unfold cost
    apply sum_bij (fun p _ => p.val)
    · intro p h
      exact (hp _).mpr ⟨(hu p).mp h,p.prop⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro p h
      obtain ⟨h1,h2⟩ := (hp p).mp h
      exact ⟨⟨p,h2⟩,(hu _).mpr h1,rfl⟩
    · intro p _
      exact localContact_eq p
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero ht

end
end Global366.Fixed
#print axioms Global366.Fixed.dilation_series
#print axioms Global366.Fixed.all_contacts
