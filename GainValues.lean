import GainState

/-! Attained values in the two notations, including the constraint
on the second output. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

variable (B : Link F z U) {k : Key → ℕ} {H : Col F → Prop} {i : Fin 8}

def price (k : Key → ℕ) (i : Fin 8) :=
  sInf (scaledValues B.rows B.scale k (key i))

theorem price_min (hk : State B k H) (i : Fin 8) :
    IsLeast (scaledValues B.rows B.scale k (key i)) (price B k i) := by
  have h := scaled_least B.rows B.indep B.scale B.nonzero k hk.1 (key i)
  rw [price,h.csInf_eq]
  exact h

def NextValue (F : Fontaine p) (z : ℂ_[p]) (U : F.A) (j : ℕ)
    (H : Col F → Prop) (a : ℝ) : Prop :=
  ∃ X y, H X ∧ Represents F j U z X y ∧ fst y = 0 ∧ VExact p.val (-snd y) a

theorem first_set (hk : State B k H) (hi : k (key i) = 0) :
    {a | JSingle F z U i.val H a} = scaledValues B.rows B.scale k (key i) := by
  ext a
  constructor
  · rintro ⟨W,y,hw,hy,he⟩
    obtain ⟨Y,rfl⟩ := onto_pair W
    refine ⟨Y,(hk.2 Y).mpr hw,?_,?_⟩
    · rw [hi,(agree B i Y hy).1]
      exact he.ne
    · rw [hi,(agree B i Y hy).1]
      exact he.log_eq
  · rintro ⟨Y,hy,hn,rfl⟩
    obtain ⟨y,hr,h1,_⟩ := B.lift i Y
    refine ⟨_,y,(hk.2 Y).mp hy,hr,?_⟩
    rw [hi,h1] at hn ⊢
    exact VExact.of_log hn

theorem second_set (hk : State B k H) (hi : k (key i) = 0) :
    {a | NextValue F z U i.val H a} =
      scaledValues B.rows B.scale (bump k i) (key i) := by
  ext a
  have hk' := next_one B hk hi
  constructor
  · rintro ⟨W,y,hw,hy,h0,he⟩
    obtain ⟨Y,rfl⟩ := onto_pair W
    have h1 := (K1_iff F (B.shift _) hy).mpr h0
    refine ⟨Y,(hk'.2 Y).mpr ⟨hw,h1⟩,?_,?_⟩
    · rw [at_bump hi,(agree B i Y hy).2 h0]
      exact he.ne
    · rw [at_bump hi,(agree B i Y hy).2 h0]
      exact he.log_eq
  · rintro ⟨Y,hy,hn,rfl⟩
    obtain ⟨y,hr,_,h2⟩ := B.lift i Y
    obtain ⟨hw,h1⟩ := (hk'.2 Y).mp hy
    have h0 := (K1_iff F (B.shift _) hr).mp h1
    refine ⟨_,y,hw,hr,h0,?_⟩
    rw [at_bump hi,h2 h0] at hn ⊢
    exact VExact.of_log hn

theorem single_min (hk : State B k H) (hi : k (key i) = 0) :
    IsLeast {a | JSingle F z U i.val H a} (price B k i) := by
  rw [first_set B hk hi]
  exact price_min B hk i

theorem double_min (hk : State B k H) (hi : k (key i) = 0) :
    IsLeast {a | JDouble F z U i.val H a} (price B k i + price B (bump k i) i) := by
  obtain ⟨⟨X,x,hx,hr,ha⟩,hmin⟩ := single_min B hk hi
  have hs := price_min B (next_one B hk hi) i
  rw [← second_set B hk hi] at hs
  obtain ⟨⟨Y,y,hy,ht,h0,hb⟩,hmin'⟩ := hs
  refine ⟨⟨X,Y,x,y,hx,hy,hr,ht,h0,ha.mul hb⟩,?_⟩
  rintro a ⟨W,V,b,c,hw,hv,he,hf,hz,h⟩
  have h1 := VExact.of_log (p:=p.val) (left_ne_zero_of_mul h.ne)
  have h2 := VExact.of_log (p:=p.val) (right_ne_zero_of_mul h.ne)
  have heq := (h1.mul h2).log_eq.symm.trans h.log_eq
  exact (add_le_add (hmin ⟨W,b,hw,he,h1⟩) (hmin' ⟨V,c,hv,hf,hz,h2⟩)).trans_eq heq

end
end Global366.GainLink
#print axioms Global366.GainLink.first_set
#print axioms Global366.GainLink.second_set
#print axioms Global366.GainLink.double_min
