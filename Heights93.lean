import Price93
import Mathlib.Analysis.Complex.Basic

/- An elementary check of the archimedean step. No zero-counting theorem
is needed. We use the four roots with multiplicity and their product. -/
namespace Weighted93
open Real Finset
noncomputable section

def Y : ℝ := 2^60

def Radius (A x : ℝ) : Prop :=
  0 < x ∧ |x-1| * |x-9|^3 ≤ 64*A*x^3 ∧ 64*A*x^3 ≤ (x+1)*(x+9)^3

theorem radius_of_root {z c : ℂ} {A : ℝ} (hz : z ≠ 0)
    (hc : ‖c‖ = 64*A) (hf : (z-1)*(z-9)^3 = c*z^3) : Radius A ‖z‖ := by
  have h := congrArg norm hf
  simp only [norm_mul,norm_pow,hc] at h
  have hr : |‖z‖-9| ≤ ‖z-9‖ := by
    simpa using (abs_norm_sub_norm_le z ((9:ℕ):ℂ))
  have hl : |‖z‖-1| ≤ ‖z-1‖ := by simpa using abs_norm_sub_norm_le z 1
  have hr' : ‖z-9‖ ≤ ‖z‖+9 := by simpa using norm_sub_le z ((9:ℕ):ℂ)
  have hl' : ‖z-1‖ ≤ ‖z‖+1 := by simpa using norm_sub_le z 1
  unfold Radius
  rw [← h]
  refine ⟨norm_pos_iff.mpr hz, ?_, ?_⟩ <;> gcongr

theorem bigY : 10^18 ≤ Y := by unfold Y; norm_num
theorem ypos : 0 < Y := by unfold Y; norm_num

theorem small {A x : ℝ} (hA : Y ≤ A) (h : Radius A x) (hx : x ≤ 1) :
    x^3 ≤ 12/Y ∧ 1 ≤ 64*A*x^3 := by
  obtain ⟨hp,h1,h2⟩ := h
  have h3 : 64*A*x^3 ≤ (1+1:ℝ)*(1+9)^3 := h2.trans (by gcongr)
  have h4 : x^3 ≤ (1/1000:ℝ)^3 := by
    have he : 64*(10:ℝ)^18*x^3 ≤ 64*A*x^3 := by
      have ha := bigY.trans hA
      gcongr
    linarith only [he,h3]
  have hu := (pow_le_pow_iff_left₀ hp.le (by norm_num : (0:ℝ) ≤ 1/1000)
    (by decide : 3 ≠ 0)).mp h4
  constructor
  · have he : 64*Y*x^3 ≤ 64*A*x^3 := by gcongr
    have hn : (x+1)*(x+9)^3 ≤ (1/1000+1:ℝ)*(1/1000+9)^3 := by gcongr
    apply (le_div_iff₀ ypos).mpr
    linarith only [he,h2,hn]
  · have he : (1/2:ℝ) ≤ |x-1| := by linarith only [hu,neg_le_abs (x-1)]
    have hf : (8:ℝ) ≤ |x-9| := by linarith only [hu,neg_le_abs (x-9)]
    exact le_trans (by norm_num : (1:ℝ) ≤ 1/2*8^3) ((show (1:ℝ)/2*8^3 ≤
      |x-1| * |x-9|^3 by gcongr).trans h1)

theorem large {A x : ℝ} (hA : Y ≤ A) (h : Radius A x) (hx : 1 < x) :
    A/32 ≤ x ∧ x ≤ 64*A+28 := by
  obtain ⟨hp,h1,h2⟩ := h
  have hu : (x+1)*(x+9)^3 ≤ (2*x)*(10*x)^3 := by
    gcongr <;> linarith
  have hb : 64*A ≤ 2000*x := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^3)).mp
    linarith only [hu,h2]
  have ha := bigY.trans hA
  have hl : (x-28)*x^3 ≤ (x-1)*(x-9)^3 := by
    linarith only [sq_nonneg (x-2),show 10 ≤ x by linarith only [ha,hb]]
  have hd : (x-1)*(x-9)^3 ≤ |x-1| * |x-9|^3 := by
    have : 9 ≤ x := by linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ x-1), abs_of_nonneg (by linarith : 0 ≤ x-9)]
  have he := (mul_le_mul_iff_left₀ (by positivity : 0 < x^3)).mp (hl.trans (hd.trans h1))
  constructor <;> linarith

theorem one_large {A : ℝ} (hA : Y ≤ A) (t : Fin 4 → ℝ) (h : ∀ i, Radius A (t i))
    (hprod : ∏ i, t i = 729) : ∃ j, (1 < t j) ∧ ∀ i, i ≠ j → t i ≤ 1 := by
  have ha := bigY.trans hA
  have hap : 0 < A := ypos.trans_le hA
  obtain ⟨j,hj⟩ : ∃ j, 1 < t j := by
    by_contra! hall
    have hp : ∏ i, t i ≤ ∏ _i : Fin 4, (1:ℝ) :=
      prod_le_prod₀ (fun i _ => (h i).1.le) (fun i _ => hall i)
    rw [hprod,prod_const_one] at hp
    norm_num at hp
  refine ⟨j,hj,?_⟩
  intro i hij
  by_contra! hi
  let f := fun k => 64*A*(t k)^3
  have hbase (k : Fin 4) (hk : 1 < t k) : 64*A ≤ f k := by
    have ho : 1 ≤ (t k)^3 := one_le_pow₀ hk.le
    exact le_mul_of_one_le_right (by positivity) ho
  have hmin (k : Fin 4) : 1 ≤ f k := by
    rcases le_or_gt (t k) 1 with hle|hgt
    · exact (small hA (h k) hle).2
    · exact le_trans (by linarith only [ha]) (hbase k hgt)
  have sub : f i * f j ≤ ∏ k, f k := by
    have hb : (1:ℝ) ≤ ∏ k ∈ (univ.erase j).erase i, f k := by
      let S := (univ.erase j).erase i
      have ht : ∏ _k ∈ S, (1:ℝ) ≤ ∏ k ∈ S, f k :=
        prod_le_prod₀ (fun _ _ => by norm_num) (fun k _ => hmin k)
      rwa [prod_const_one] at ht
    have hmi : i ∈ (univ.erase j : Finset (Fin 4)) := by simp [hij]
    rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ _ hmi]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (by linarith only [hmin i]) hb) (by linarith only [hmin j])
  have he : ∏ k, f k = (64*A)^4 * (729:ℝ)^3 := by
    simp only [f,prod_mul_distrib,prod_pow,hprod,prod_const,card_univ,Fintype.card_fin,mul_pow]
  have hb : 64*A*(A/32)^3 ≤ f j := by
    have hc := (large hA (h j) hj).1
    unfold f
    gcongr
  have hd := mul_le_mul (hbase i hi) hb (by positivity) (by linarith only [hmin i])
  have impossible := hd.trans (sub.trans_eq he)
  have hpos : 0 < (A-10^17)*A^4 := mul_pos (by linarith only [ha]) (by positivity)
  linarith only [impossible,hpos,show 0 ≤ A^4 by positivity]
theorem log_upper {x M : ℝ} (hx : 1 < x) (hM : 2^60 ≤ M) (h : x ≤ 64*M+28) :
    log x ≤ log M + 6*log 2 + 32/2^60 := by
  have hm : 0 < M := by linarith
  have he : 64*M+28 ≤ M*2^6*(1+32/2^60) := by linarith only [hM]
  have hh := log_le_log (by linarith : 0 < x) (h.trans he)
  rw [log_mul (by positivity) (by norm_num),log_mul hm.ne' (by norm_num),log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hf := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+32/2^60)
  linarith only [hh,hf]

theorem heights {A : ℝ} (ha : Y ≤ A)
    (t u : Fin 4 → ℝ) (h : ∀ i, Radius A (t i))
    (hprod : ∏ i, t i = 729) (hu : ∀ i, 0 < u i ∧ (u i)^3 = t i) :
    (∑ i, log (1+u i)) / 4 ≤ log A / 12 + log 2 / 2 + 0.010 := by
  obtain ⟨j,hj,hrest⟩ := one_large ha t h hprod
  let K := log A / 3 + 2 * log 2 + 0.0001
  have hpoint (i : Fin 4) :
      log (1 + u i) ≤ 0.013 + (if i = j then K-0.013 else 0) := by
    obtain ⟨hi,he⟩ := hu i
    split
    next hij =>
      subst i
      obtain ⟨h1,h2⟩ := large ha (h j) hj
      have hb : (10:ℝ)^5 ≤ u j := by
        apply (pow_le_pow_iff_left₀ (by norm_num) hi.le (by decide : 3 ≠ 0)).mp
        rw [he]
        unfold Y at ha
        linarith
      have hh := log_upper hj ha h2
      rw [← he,log_pow] at hh
      norm_num only [Nat.cast_ofNat] at hh
      have hs : log (1+(u j)⁻¹) ≤ 1/10^5 := by
        have hn := one_div_le_one_div_of_le (by norm_num) hb
        rw [one_div] at hn
        linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+(u j)⁻¹),
          show (u j)⁻¹ ≤ 1 / 10^5 by simpa only [one_div] using hn]
      rw [show 1+u j=u j*(1+(u j)⁻¹) by field_simp; ring,
        log_mul hi.ne' (by positivity)]
      unfold K
      linarith only [hs,hh]
    next hij =>
      have hb : u i ≤ 0.013 := by
        apply (pow_le_pow_iff_left₀ hi.le (by norm_num) (by decide : 9 ≠ 0)).mp
        rw [show u i ^ 9 = (u i ^ 3)^3 by ring, he]
        exact (small ha (h i) (hrest i hij)).1.trans (by unfold Y; norm_num)
      linarith only [hb,log_le_sub_one_of_pos (by positivity : 0 < 1+u i)]
  have ht := sum_le_sum (s:=univ) (fun i _ => hpoint i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  simp only [sum_ite_eq',mem_univ,ite_true,Nat.cast_ofNat] at ht
  unfold K at ht
  linarith only [ht]

/-- Here z=t² and u=|U|². The comparison and the table of local
contributions must be obtained for one common g. -/
def Raw (a : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (g : ℕ → ℝ) (c : ℂ) (z : Fin 4 → ℂ) (u : Fin 4 → ℝ),
    a.primeFactors ⊆ S ∧ (∀ p ∈ S, Nat.Prime p) ∧ 2 ∈ S ∧ 3 ∈ S ∧ Local a S g ∧
    ‖c‖ = 64*(a:ℝ) ∧ (∀ i, z i ≠ 0 ∧ (z i-1)*(z i-9)^3 = c*(z i)^3) ∧
    (∏ i, ‖z i‖) = 729 ∧ (∀ i, 0 < u i ∧ (u i)^3 = ‖z i‖) ∧
    ∑ p ∈ S, g p * log p ≤ (∑ i, log (1+u i)) / 4 + log 3 / 2 - 0.6435

theorem from_raw {a : ℕ} (ha : 2^60 ≤ a) (h : Raw a) : Estimates a := by
  obtain ⟨S,g,c,z,u,hs,hp,h2,h3,hl,hc,hz,hprod,hu,ht⟩ := h
  refine ⟨S,g,hs,hp,h2,h3,hl,?_⟩
  have hA : Y ≤ a := by unfold Y; exact_mod_cast ha
  have hh := heights hA (fun i => ‖z i‖) u
    (fun i => radius_of_root (hz i).1 hc (hz i).2) hprod hu
  linarith only [hh,ht]
end
end Weighted93
