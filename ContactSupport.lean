import FiniteJet
import SmallFlags
import LineGeometry

/-! A finite exceptional set for all flags below the weight cutoff.
    Although each first row has infinitely many completions, the
    determinant and the local contact depend only on the line. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Fontaine93 Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {E : Type} [Field E] [NumberField E]

theorem eventually_no_contact (a : Flag) {x y : E} (h : Nonrational x y) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v : PPlace E p.val, contactAt a p v x y = 0 := by
  have hx : x ≠ 0 := by simpa using h.2 0
  filter_upwards [eventually_unit_at hx,eventually_unit_at h.1,eventually_unit_at (det_ne a h)]
    with p hx hy hd
  intro v
  rw [contactAt,logSize,← norm_atPlace,← norm_atPlace,← norm_atPlace,
    hx v,hy v,hd v,max_self,sub_self]

theorem eventually_no_short_contact {x y : E} (h : Nonrational x y) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ f : Flag, flagHeight f < Bsource/2 →
      ∀ v : PPlace E p.val, contactAt f p v x y = 0 := by
  have hl : ∀ᶠ p : Nat.Primes in cofinite, ∀ a ∈ shortLines, ∀ f : Flag,
      ((f.i,f.j) = a ∨ (-f.i,-f.j) = a) → ∀ v : PPlace E p.val,
      contactAt f p v x y = 0 := by
    refine shortLines.eventually_all.mpr ?_
    intro a ha
    obtain ⟨g,hg,_⟩ := shortLines_realized a ha
    filter_upwards [eventually_no_contact g h] with p hp
    intro f hf v
    have hs : sameLine f g := by
      rw [← hg] at hf
      rcases hf with eq|eq
      · obtain ⟨hi,hj⟩ := Prod.mk.inj eq
        rw [sameLine,hi,hj,mul_comm]
      · obtain ⟨hi,hj⟩ := Prod.mk.inj eq
        rw [sameLine,← hi,← hj]
        ring
    rw [same_contact hs]
    exact hp v
  filter_upwards [hl] with p hp
  intro f hf
  rcases shortFlag_mem f hf with h1|h2
  · exact hp _ h1 f (Or.inl rfl)
  · exact hp _ h2 f (Or.inr rfl)

theorem shortOutside (x y : E) (h : Nonrational x y) :
    ∃ S : Finset Nat.Primes, ∀ p ∉ S, ∀ (v : PPlace E p.val) (t : Test p),
      Fits t (atPlace p v x) (atPlace p v y) → flagHeight t.f < Bsource/2 →
      VExact p.val t.s 0 := by
  have hf := eventually_cofinite.mp (eventually_no_short_contact h)
  refine ⟨hf.toFinset,?_⟩
  intro p hp v t ht hshort
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_not] at hp
  obtain ⟨c,hc,hd⟩ := contact_depth (a:=t.f) h ht (by rw [sameLine,mul_comm])
  rw [hp t.f hshort v] at hd
  have hlog : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  have he := (mul_eq_zero.mp hd.symm).resolve_right hlog.ne'
  rwa [he] at hc

end
end Global366
#print axioms Global366.eventually_no_contact
#print axioms Global366.eventually_no_short_contact
#print axioms Global366.shortOutside
