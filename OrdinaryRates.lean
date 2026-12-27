import HarmonicTwo
import QuarticRates

/- Test parameters for the ordinary marked branches. -/
namespace FourPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false

theorem short_bench {e : ℕ} (he : 4 ≤ e) :
    ∃ c d : ℝ, c ≤ e ∧ d ≤ (e:ℝ)-1 ∧ 0 ≤ d ∧ d ≤ c ∧
      (e:ℝ)*shortRate e ≤ score (7/2) (hex.weightLog true) c d := by
  by_cases h4 : e=4
  · subst e
    exact ⟨4,3,by norm_num,by norm_num,by norm_num,by norm_num,
      by simpa [shortRate] using HarmonicTwo.rates.1⟩
  by_cases h5 : e=5
  · subst e
    exact ⟨5,4,by norm_num,by norm_num,by norm_num,by norm_num,
      by simpa [shortRate] using HarmonicTwo.rates.2.1⟩
  by_cases h6 : e=6
  · subst e
    exact ⟨6,5,by norm_num,by norm_num,by norm_num,by norm_num,
      by simpa [shortRate] using HarmonicTwo.rates.2.2.1⟩
  have he' : (7:ℝ) ≤ e := by exact_mod_cast (show 7 ≤ e by omega)
  have pos : 0 ≤ (e:ℝ)/7 := by positivity
  refine ⟨e/7*7,e/7*6,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [score_scale _ _ _ _ pos]
  simp only [shortRate,ite_eq_right h4,ite_eq_right h5,ite_eq_right h6]
  linarith only [mul_le_mul_of_nonneg_left HarmonicTwo.rates.2.2.2.1 pos]

theorem long_bench {e : ℕ} (he : 3 ≤ e) :
    ∃ c d : ℝ, c ≤ e ∧ d ≤ (e:ℝ)-1 ∧ 0 ≤ d ∧ d ≤ c ∧
      (e:ℝ)*longRate e ≤ score (7/2) (hex.weightLog false) c d := by
  by_cases h3 : e=3
  · subst e
    exact ⟨2.88,2,by norm_num,by norm_num,by norm_num,by norm_num,
      by simpa [longRate] using HarmonicTwo.rates.2.2.2.2.1⟩
  have he' : (4:ℝ) ≤ e := by exact_mod_cast (show 4 ≤ e by omega)
  have pos : 0 ≤ (e:ℝ)/4 := by positivity
  refine ⟨e/4*4,e/4*3,by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [score_scale _ _ _ _ pos]
  simp only [longRate,ite_eq_right h3]
  linarith only [mul_le_mul_of_nonneg_left HarmonicTwo.rates.2.2.2.2.2 pos]

end
end FourPair

#print axioms FourPair.short_bench
#print axioms FourPair.long_bench
