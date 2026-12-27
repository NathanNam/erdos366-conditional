import Integrals93
namespace Spectral93
open Real intervalIntegral
noncomputable section

theorem integrated_scaled (s c d w f : ℝ) (hs : 0 ≤ s) :
    integrated (s*c) (s*d) (s*w) f = s * integrated c d w f := by
  have h1 : layerOne (s*c) (s*w) = fun r => s*layerOne c w r := by
    funext r
    unfold layerOne
    rw [mul_min_of_nonneg _ _ hs]
    congr 1 <;> ring
  have h2 : layerTwo (s*c) (s*d) (s*w) = fun r => s*layerTwo c d w r := by
    funext r
    unfold layerTwo
    rw [mul_min_of_nonneg _ _ hs, mul_min_of_nonneg _ _ hs]
    simp only [mul_sub, ← mul_div_assoc]
    rw [show s * (2*c) = 2*(s*c) by ring]
  unfold integrated
  rw [h1,h2,integral_const_mul,integral_const_mul,integral_const_mul]
  ring

theorem from_q {s c d w f k : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (hdc : d ≤ c) (hw : 0 < w)
    (h : k ≤ Q c d w f) : s*k ≤ integrated (s*c) (s*d) (s*w) f := by
  rw [integrated_scaled s c d w f hs,integrated_eq hd hdc hw]
  exact mul_le_mul_of_nonneg_left h hs

theorem scaled1 (s : ℝ) (hs : 0 ≤ s) :
    s*(27/50) ≤ integrated (s*(1)) (s*(2/3)) (s*(5167/12500)) (4/3) ∧
    s*(1247/5000) ≤ integrated (s*(1)) (s*(2/3)) (s*(5549/20000)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row1.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row1.2⟩

theorem scaled2 (s : ℝ) (hs : 0 ≤ s) :
    s*(101/200) ≤ integrated (s*(7/4)) (s*(1/2)) (s*(21/50)) (4/3) ∧
    s*(27/125) ≤ integrated (s*(7/4)) (s*(1/2)) (s*(5549/20000)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row2.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row2.2⟩

theorem scaled3 (s : ℝ) (hs : 0 ≤ s) :
    s*(22/25) ≤ integrated (s*(2)) (s*(1)) (s*(18/25)) (4/3) ∧
    s*(413/1000) ≤ integrated (s*(2)) (s*(1)) (s*(47/100)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row3.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row3.2⟩

theorem scaled4 (s : ℝ) (hs : 0 ≤ s) :
    s*(489/1000) ≤ integrated (s*(3/2)) (s*(1/2)) (s*(19/50)) (4/3) ∧
    s*(27/125) ≤ integrated (s*(3/2)) (s*(1/2)) (s*(5549/20000)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row4.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row4.2⟩

theorem scaled5 (s : ℝ) (hs : 0 ≤ s) :
    s*(1263/1000) ≤ integrated (s*(5/2)) (s*(3/2)) (s*(5023/5000)) (4/3) ∧
    s*(117/200) ≤ integrated (s*(5/2)) (s*(3/2)) (s*(6451/10000)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row5.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row5.2⟩

theorem scaled6 (s : ℝ) (hs : 0 ≤ s) :
    s*(1147/500) ≤ integrated (s*(4)) (s*(3)) (s*(33961/20000)) (4/3) ∧
    s*(134/125) ≤ integrated (s*(4)) (s*(3)) (s*(62427/50000)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row6.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row6.2⟩

theorem scaled7 (s : ℝ) (hs : 0 ≤ s) :
    s*(2943/1000) ≤ integrated (s*(5)) (s*(4)) (s*(53697/25000)) (4/3) ∧
    s*(349/250) ≤ integrated (s*(5)) (s*(4)) (s*(40801/25000)) 12 := by
  exact ⟨from_q hs (by norm_num) (by norm_num) (by norm_num) row7.1,
    from_q hs (by norm_num) (by norm_num) (by norm_num) row7.2⟩

end
end Spectral93
