import GaussianDepth
import ColumnWitness

/-! A column in the doubled slot-zero kernel. Start with ξ₀ times
an axis and correct its second reading with a Teichmüller multiple
of the pure first-kernel relation. The correction is strictly smaller
at the next slot. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

open TrivSqZeroExt
variable (F : Fontaine p) {s : ℂ_[p]} {U : F.A} {x a b c : ℝ}

private theorem val_sub (j : ℕ) (R B : F.A) (X Y : Col F) :
    value F j R s (F.ξ 0 • X - B • Y) =
    F.dual (F.frob j (F.ξ 0)) * value F j R s X -
    F.dual (F.frob j B) * value F j R s Y := by
  simp only [value,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,map_sub,map_mul]
  ring

theorem gaussianCorrect (hp : p.val=2) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hs : VBound p.val s 0) (hd : VExact p.val (F.D s) (-1))
    (he : VExact p.val (s-s^2) (1/2)) (X : Col F)
    (ha : VExact p.val (first F 0 (U^2) s X) a)
    (hb : VExact p.val (first F 1 (U^2) s X) b)
    (ha' : x ≤ a+1) (hb' : b < 2*a+3/2) :
    JSingle F s U 1 (K2 F s U 0) (1+b-x) := by
  have h0 : VExact p.val (F.atShift 0 (U^2)) x := by
    rw [map_pow,sq]
    simpa only [add_halves] using hu.mul hu
  have h1 : VExact p.val (F.atShift 1 U) x := by
    simpa [hp] using shifted_depth F ht hu 1
  have h2 : VExact p.val (F.atShift 1 (U^2)) (2*x) := by
    rw [map_pow,sq,two_mul]
    exact h1.mul h1
  let Y : Col F := (-F.br 0 s,U^2)
  have hy := pure F 0 (R:=U^2) (Y:=Y) (small hs le_rfl) (by simp [Y]; ring)
  have hy0 : VExact p.val (second F 0 (U^2) s Y) (-1+x) := by
    rw [hy.2]
    exact hd.mul h0
  have hy1 : VExact p.val (first F 1 (U^2) s Y) (1/2+2*x) := by
    have hv : F.atShift 1 (F.br 0 s) = s^2 := by
      simpa only [hp] using F.br_succ 0 (small hs le_rfl)
    rw [first_eq]
    change VExact p.val (F.atShift 1 (U^2) * F.atShift 1 (-F.br 0 s) +
      s * F.atShift 1 (U^2)) _
    rw [map_neg,hv,show ∀ u : ℂ_[p], u * -s^2 + s*u = (s-s^2)*u by intro u; ring]
    exact he.mul h2
  let z := first F 0 (U^2) s X / second F 0 (U^2) s Y
  let B := F.br 0 z
  have hz : VExact p.val z (a-(-1+x)) := ha.div hy0
  have hB : F.atShift 0 B = z := F.br_spec 0 (small hz.bound (by linarith))
  have hB' := scale_exact F 0 1 (F.br_mem 0 z) (q:=2) (by norm_num [hp])
    (show VExact p.val (F.atShift 0 B) (a-(-1+x)) by rwa [hB])
  let W := F.ξ 0 • X - B • Y
  have hk : K2 F s U 0 W := by
    have hfy : fst (value F 0 (U^2) s Y) = 0 := hy.1
    have hby : F.atShift 0 B * second F 0 (U^2) s Y = first F 0 (U^2) s X := by
      rw [hB]
      exact div_mul_cancel₀ _ hy0.ne
    simp only [second,Fontaine.atShift_apply,first] at hby
    simp [W,K2,K1,first,second,val_sub,hfy]
    linear_combination -hby
  have vx : VExact p.val (F.atShift 1 (F.ξ 0)) 1 := by
    simpa using Read366.contact F 0 1 (q:=2) (by norm_num [hp]) (by norm_num)
  have hv : VExact p.val (first F 1 (U^2) s W) (1+b) := by
    change VExact p.val (fst (value F 1 (U^2) s (F.ξ 0 • X - B • Y))) _
    rw [val_sub,fst_sub,fst_mul,fst_mul,F.fst_dual,F.fst_dual,
      ← Fontaine.atShift_apply,← Fontaine.atShift_apply,sub_eq_add_neg]
    exact (vx.mul hb).add_of_lt (hB'.mul hy1).neg.bound (by linarith)
  obtain ⟨u,hr⟩ := exists_rep F 1 h1.ne s W
  refine ⟨W,u,hk,hr,?_⟩
  have hfu : first F 1 (U^2) s W = F.atShift 1 U * fst u := by
    rw [first,← show F.dual (F.frob 1 U) * u = _ from hr,fst_mul,F.fst_dual]
    rfl
  rw [hfu] at hv
  simpa only [mul_div_cancel_left₀ _ h1.ne] using hv.div h1

theorem gaussianFirst (hp : p.val=2) (ht : U ∈ F.T)
    (hu : VExact p.val (F.atShift 0 U) (x/2))
    (hc : 0 ≤ c) (hs : VExact p.val s c) (hd : VExact p.val (F.D s) (-1))
    (he : VExact p.val (s-s^2) (1/2)) (hx : x ≤ c+1) :
    JSingle F s U 1 (K2 F s U 0) (1+min x (c-x)) := by
  have hl := hs.bound.mono hc
  rcases le_total x (c-x) with hh|hh
  · have h0 : VExact p.val (F.atShift 0 (U^2)) x := by
      rw [map_pow,sq]
      simpa only [add_halves] using hu.mul hu
    have h1 : VExact p.val (F.atShift 1 U) x := by
      simpa [hp] using shifted_depth F ht hu 1
    have h2 : VExact p.val (F.atShift 1 (U^2)) (2*x) := by
      rw [map_pow,sq,two_mul]
      exact h1.mul h1
    rw [min_eq_left hh,show 1+x=1+2*x-x by ring]
    exact gaussianCorrect F hp ht hu hl hd he (1,0) (a:=x)
      (by simpa [first_eq] using h0) (by simpa [first_eq] using h2) (by linarith) (by linarith)
  · rw [min_eq_right hh,← add_sub_assoc]
    exact gaussianCorrect F hp ht hu hl hd he (0,1) (a:=c)
      (by simpa [first_eq]) (by simpa [first_eq]) hx (by linarith)

end
end Global366
#print axioms Global366.gaussianFirst
#print axioms Global366.gaussianCorrect
