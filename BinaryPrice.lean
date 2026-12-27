import SmallRows
import FontaineEvenA93

/-! Both halves of the binary fibre. The sum of the four depths
determines the required price without ordering the roots. -/
namespace Read366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {p : Nat.Primes} (F : Fontaine p) (j : ℕ) {s : ℂ_[p]} {c d x : ℝ}

open Spectral93 Fontaine93 Profile366 Finset
variable {m : ℕ} {ζ ε U : ℂ_[p]} {h : ℝ}

def singlePrice (m : ℕ) (h w z f : ℝ) :=
  if m=3 then 9/40
  else if m=4 then integrated (3/2) 1 |w| f
  else if m=5 then integrated (7/4) (1/2) |w| f + bonus w
  else if m=6 then integrated 2 1 |w| f
  else if h=2 then integrated 2 1 |z| f
  else integrated ((m:ℝ)-4) ((m:ℝ)-5) |w| f

open scoped Classical in
def binPart (ε : ℂ_[p]) (m : ℕ) (h : ℝ) (w z : Pair) :=
  if ε=1 then singlePrice m h w.1 z.1 (4/3) else singlePrice m h w.2 z.2 12

theorem byCase (hp : p.val=2) (cs : Binary.Cases m h d)
    (hs : VExact p.val s h) (hd : VBound p.val (F.D s) d) (w z f : ℝ) :
    Tests F s f (singlePrice m h w z f) := by
  rcases cs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨hm,rfl,rfl⟩|⟨hm,rfl,rfl⟩
  · rw [singlePrice,ite_eq_left rfl]
    rw [neg_div] at hd
    exact Or.inr (Or.inl ⟨hp,fun _ _ _ => binary3 F hp hs.bound hd⟩)
  · norm_num [singlePrice]
    exact ordinary F (by norm_num) hs.bound hd (abs_nonneg _)
  · norm_num [singlePrice]
    exact five F hp hs.bound hd
  · simp only [singlePrice,show m≠3 by omega,show m≠4 by omega,show m≠5 by omega,
      ite_false,ite_true]
    split <;> exact ordinary F (by norm_num) hs.bound hd (abs_nonneg _)
  · have hj : (7:ℝ) ≤ m := by exact_mod_cast hm
    simp only [singlePrice,show m≠3 by omega,show m≠4 by omega,show m≠5 by omega,
      show m≠6 by omega,show (m:ℝ)-4≠2 by linarith,ite_false]
    exact ordinary F (by linarith) hs.bound hd (abs_nonneg _)

theorem fromBinary (hp : p.val=2) (cs : Binary.Cases m h d)
    (ch : Binary.Chart F ε ζ U h d) (w z : Pair) :
    Row F ζ U (binPart ε m h w z) := by
  obtain ⟨_,_,_,f,_,hf,he,hs,hd⟩ := ch
  have hn : 0 ≤ h := by
    rcases cs with ⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩|⟨hm,e,_⟩ <;> try linarith
    have hv : (7:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨f,0,he,hs.bound.mono hn,?_⟩
  rw [mul_zero,sub_zero]
  rcases hf with ⟨e,hf⟩|⟨e,hf⟩
  · rw [binPart,ite_eq_left e,hf]
    norm_num
    exact byCase F hp cs hs hd _ _ _
  · have hh : ε ≠ 1 := by rw [e]; norm_num
    rw [binPart,ite_eq_right hh,hf]
    norm_num
    exact byCase F hp cs hs hd _ _ _

theorem binPair (he : ε^2=1) (m : ℕ) (h : ℝ) (w z : Pair) :
    binPart ε m h w z + binPart (-ε) m h w z =
      singlePrice m h w.1 z.1 (4/3) + singlePrice m h w.2 z.2 12 := by
  rcases sq_eq_one_iff.mp he with rfl|rfl
  · norm_num [binPart]
  · norm_num [binPart,add_comm]

theorem binSum (he : ε^2=1) (hm : 3 ≤ m)
    (v : Fin 4 → ℝ) (hv : ∑ i, v i = (m:ℝ)+2)
    (cs : ∀ i, ∃ d, Binary.Cases m (v i) d) (w z : Pair) :
    (∑ i, ∑ _ : Fin 3, binPart ε m (v i) w z) +
    (∑ i, ∑ _ : Fin 3, binPart (-ε) m (v i) w z) = 24*binary m w z := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    ← mul_add,← Finset.sum_add_distrib,binPair he]
  push_cast
  by_cases sm : m ≤ 6
  · interval_cases m <;> norm_num [binary,singlePrice,both,Pivot93.zero_rows.2.1] <;> ring
  have h7 : (7:ℝ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
  let L := both 2 1 z
  let M := both ((m:ℝ)-4) ((m:ℝ)-5) w
  let P := fun i => singlePrice m (v i) w.1 z.1 (4/3) + singlePrice m (v i) w.2 z.2 12
  have hP (i : Fin 4) : P i * ((m:ℝ)-6) =
      L*((m:ℝ)-6)+(v i-2)*(M-L) := by
    dsimp only [P]
    simp only [singlePrice,show m≠3 by omega,show m≠4 by omega,show m≠5 by omega,
      show m≠6 by omega,ite_false]
    obtain ⟨d,hi⟩ := cs i
    rcases hi with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,e,_⟩|⟨_,e,_⟩
    · omega
    · omega
    · omega
    · rw [e,ite_eq_left rfl,ite_eq_left rfl,sub_self,zero_mul,add_zero]
      rfl
    · rw [e,ite_eq_right (show (m:ℝ)-4≠2 by linarith),ite_eq_right (show (m:ℝ)-4≠2 by linarith)]
      unfold M L both
      ring
  have hl := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hP i)
  rw [← sum_mul] at hl
  conv_rhs at hl => rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,hv]
  norm_num at hl
  have hh : ∑ i, P i = M + 3*L := by
    apply mul_right_cancel₀ (show (m:ℝ)-6≠0 by linarith)
    rw [hl]
    ring
  simp only [binary,show m≠0 by omega,show m≠3 by omega,show m≠4 by omega,
    show m≠5 by omega,show m≠6 by omega,ite_false]
  change 3 * ∑ i, P i = 24 * ((M+3*L)/8)
  rw [hh]
  ring

end
end Read366
#print axioms Read366.fromBinary
#print axioms Read366.binSum
