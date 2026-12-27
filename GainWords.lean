import GainValues

/-! Minima of the six shifted words on the rank-two list lattice. -/
namespace Global366.GainLink
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open Read366 TrivSqZeroExt Polynomial Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {F : Fontaine p} {z : ℂ_[p]} {U : F.A}

variable (B : Link F z U) {k : Key → ℕ} {H : Col F → Prop} {i : Fin 8}

def pay (k : Key → ℕ) (L : List (Fin 8)) :=
  scaledCost B.rows B.scale k (L.map key)

theorem pay_step (k : Key → ℕ) (i : Fin 8) (L : List (Fin 8)) :
    pay B k (i::L) = price B k i / (p.val:ℝ)^i.val + pay B (bump k i) L := by
  rw [pay,List.map_cons,scaledCost,Rows.discount,B.slot,one_div,inv_mul_eq_div]
  rfl

theorem pay_zero (k : Key → ℕ) : pay B k [] = 0 := rfl

theorem after1 (i : Fin 8) : State B (bump 0 i) (K1 F z U i.val) := by
  simpa only [true_and] using next_one B (start B) (i:=i) rfl

theorem after2 (i : Fin 8) : State B (bump (bump 0 i) i) (K2 F z U i.val) := by
  simpa only [true_and] using next_two B (start B) (i:=i) rfl

theorem word1 : IsLeast {x | J1 F z U x} (pay B 0 [0]) := by
  rw [pay_step,pay_zero,Fin.val_zero,pow_zero,div_one,add_zero]
  exact single_min B (start B) (i:=0) rfl

theorem word2 : IsLeast {x | J2 F z U x} (pay B 0 [0,0]) := by
  simp only [pay_step,pay_zero,Fin.val_zero,pow_zero,div_one,add_zero]
  exact double_min B (start B) (i:=0) rfl

theorem joined {P Q : ℝ → Prop} {a b : ℝ}
    (ha : IsLeast {x | P x} a) (hb : IsLeast {x | Q x} b) (p : Nat.Primes) :
    IsLeast {x | ∃ u v, P u ∧ Q v ∧ x = u + v/p.val} (a+b/p.val) := by
  refine ⟨⟨a,b,ha.1,hb.1,rfl⟩,?_⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact add_le_add (ha.2 hu) (div_le_div_of_nonneg_right (hb.2 hv) (by positivity))

theorem word21 : IsLeast {x | J21 F z U x} (pay B 0 [0,0,1]) := by
  unfold J21
  have h := joined (word2 B) (single_min B (after2 B 0) (i:=1) (by decide)) p
  simpa only [pay_step,pay_zero,Fin.val_zero,Fin.val_one,pow_zero,pow_one,div_one,add_zero,
    add_assoc] using h

theorem word22 : IsLeast {x | J22 F z U x} (pay B 0 [0,0,1,1]) := by
  unfold J22
  have h := joined (word2 B) (double_min B (after2 B 0) (i:=1) (by decide)) p
  simpa only [pay_step,pay_zero,Fin.val_zero,Fin.val_one,pow_zero,pow_one,div_one,add_zero,
    add_div,add_assoc] using h

theorem word12 : IsLeast {x | J12 F z U x} (pay B 0 [0,1,1]) := by
  unfold J12
  have h := joined (word1 B) (double_min B (after1 B 0) (i:=1) (by decide)) p
  simpa only [pay_step,pay_zero,Fin.val_zero,Fin.val_one,pow_zero,pow_one,div_one,add_zero,
    add_div,add_assoc] using h

theorem word121 : IsLeast {x | J121 F z U x} (pay B 0 [0,1,1,2]) := by
  have hs := next_two B (after1 B 0) (i:=1) (by decide)
  have hm := single_min B hs (i:=2) (by decide)
  have he : pay B 0 [0,1,1,2] = pay B 0 [0,1,1] +
      price B (bump (bump (bump 0 0) 1) 1) 2 / (p.val:ℝ)^2 := by
    simp only [pay_step,pay_zero,add_zero,add_assoc]
    rfl
  rw [he]
  obtain ⟨⟨u,v,hu,hv,heq⟩,hmin⟩ := word12 B
  refine ⟨⟨u,v,_,hu,hv,hm.1,by rw [heq]⟩,?_⟩
  rintro _ ⟨a,b,c,ha,hb,hc,rfl⟩
  exact add_le_add (hmin ⟨a,b,ha,hb,rfl⟩) (div_le_div_of_nonneg_right (hm.2 hc) (sq_nonneg _))

end
end Global366.GainLink
#print axioms Global366.GainLink.word1
#print axioms Global366.GainLink.word2
#print axioms Global366.GainLink.word21
#print axioms Global366.GainLink.word22
#print axioms Global366.GainLink.word12
#print axioms Global366.GainLink.word121
