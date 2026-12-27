import Kernels93
import QuarticProfile

/-! The scalar contact of the three bands as a sum first over positive
powers of a fixed prime and then over all primes. Only 2, 4 and 3
have a nonzero contribution. -/
namespace Global366
open Spectral93
noncomputable section
set_option autoImplicit false

def Cprime (p : Nat.Primes) : ℝ :=
  Real.log p.val * ∑' k : ℕ, dilation ((p.val:ℝ)^(k+1))

theorem powersContact (p : Nat.Primes) :
    HasSum (fun k : ℕ => dilation ((p.val:ℝ)^(k+1)))
      (dilation p.val + dilation ((p.val:ℝ)^2)) := by
  have z (k : ℕ) (hk : k ∉ ({0,1} : Finset ℕ)) :
      dilation ((p.val:ℝ)^(k+1))=0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
    apply dilation_tail
    calc
      (5:ℝ) ≤ 2^3 := by norm_num
      _ ≤ (p.val:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hp _
      _ ≤ (p.val:ℝ)^(k+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h : HasSum (fun k : ℕ => dilation ((p.val:ℝ)^(k+1)))
      (∑ k ∈ ({0,1} : Finset ℕ), dilation ((p.val:ℝ)^(k+1))) :=
    hasSum_sum_of_ne_finset_zero z
  simpa using h

theorem Cprime_pair (p : Nat.Primes) :
    Cprime p = Real.log p.val * (dilation p.val + dilation ((p.val:ℝ)^2)) := by
  rw [Cprime,(powersContact p).tsum_eq]

theorem Cprime_tail {p : Nat.Primes} (hp : 5 ≤ p.val) : Cprime p=0 := by
  have h : (5:ℝ) ≤ p.val := by exact_mod_cast hp
  rw [Cprime_pair,dilation_tail h,dilation_tail (by nlinarith : 5 ≤ (p.val:ℝ)^2)]
  ring

theorem allContact : HasSum Cprime Profile366.contact := by
  let a : Nat.Primes := ⟨2,Nat.prime_two⟩
  let b : Nat.Primes := ⟨3,Nat.prime_three⟩
  have z (p : Nat.Primes) (hp : p ∉ ({a,b} : Finset Nat.Primes)) : Cprime p=0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    have h2 : p.val ≠ 2 := fun h => hp.1 (Subtype.ext h)
    have h3 : p.val ≠ 3 := fun h => hp.2 (Subtype.ext h)
    have h4 : p.val ≠ 4 := by
      intro h
      have k := p.prop
      rw [h] at k
      exact (by decide : ¬Nat.Prime 4) k
    have h := p.prop.two_le
    exact Cprime_tail (by omega)
  have e : HasSum Cprime (∑ p ∈ ({a,b} : Finset Nat.Primes), Cprime p) :=
    hasSum_sum_of_ne_finset_zero z
  have hab : a ≠ b := by
    intro h
    have bad : (2:ℕ)=3 := congrArg (fun p : Nat.Primes => p.val) h
    omega
  have fin : (∑ p ∈ ({a,b} : Finset Nat.Primes), Cprime p) = Profile366.contact := by
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hab),Finset.sum_singleton,
      Cprime_pair,Cprime_pair,Profile366.contact,← scalar_contact]
    change Real.log (↑(2:ℕ)) * (dilation (↑(2:ℕ)) + dilation ((↑(2:ℕ):ℝ)^2)) +
      Real.log (↑(3:ℕ)) * (dilation (↑(3:ℕ)) + dilation ((↑(3:ℕ):ℝ)^2)) = _
    push_cast
    rw [show (2:ℝ)^2=4 by norm_num,dilation_tail (by norm_num : (5:ℝ) ≤ 3^2)]
    ring
  rwa [fin] at e

end
end Global366
#print axioms Global366.powersContact
#print axioms Global366.allContact
