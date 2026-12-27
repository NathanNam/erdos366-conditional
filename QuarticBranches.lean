import QuarticRates
import QuarticPlaces

namespace FourPair
set_option autoImplicit false

theorem branches {z : ℤ} (h0 : z ≠ 0) (h1 : z-1 ≠ 0)
    (hu : Nat.Full 4 z.natAbs) (ht : Nat.Full 3 (z-1).natAbs) (p : Nat.Primes) :
    let e := z.natAbs.factorization p.val
    let f := (z-1).natAbs.factorization p.val
    (4 ≤ e ∧ f=0 ∧ p.val ∣ z.natAbs) ∨
    (3 ≤ f ∧ e=0 ∧ ¬p.val ∣ z.natAbs) ∨
    (e=0 ∧ f=0 ∧ p.val ≠ 2) := by
  have hn := Int.natAbs_ne_zero.mpr h0
  have hn' := Int.natAbs_ne_zero.mpr h1
  by_cases he : p.val ∣ z.natAbs
  · have hf : ¬ p.val ∣ (z-1).natAbs := by
      intro hf
      have d : (p.val:ℤ) ∣ 1 := by
        simpa using dvd_sub (Int.natCast_dvd.mpr he) (Int.natCast_dvd.mpr hf)
      exact p.property.not_dvd_one (Int.natCast_dvd.mp d)
    exact Or.inl ⟨(p.property.pow_dvd_iff_le_factorization hn).mp
      (hu _ (Nat.mem_primeFactors.mpr ⟨p.property,he,hn⟩)),
      Nat.factorization_eq_zero_of_not_dvd hf, he⟩
  have ze := Nat.factorization_eq_zero_of_not_dvd he
  by_cases hf : p.val ∣ (z-1).natAbs
  · exact Or.inr (Or.inl ⟨(p.property.pow_dvd_iff_le_factorization hn').mp
      (ht _ (Nat.mem_primeFactors.mpr ⟨p.property,hf,hn'⟩)), ze, he⟩)
  refine Or.inr (Or.inr ⟨ze,Nat.factorization_eq_zero_of_not_dvd hf,?_⟩)
  intro eq
  rw [eq] at he hf
  omega

end FourPair
#print axioms FourPair.branches

