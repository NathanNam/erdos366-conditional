import BestBasis

/-! Every local supremum over all integral flag bases, reading orders
and weights is attained. The maximizing test can be chosen permitted. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {p : Nat.Primes}

variable {x y : E}

def onLine (f : Flag) (a : ℤ × ℤ) :=
  (f.i,f.j) = a ∨ (-f.i,-f.j) = a

theorem onLine_same {t u : Flag} {a : ℤ × ℤ} (h : onLine t a) (g : onLine u a) :
    sameLine t u := by
  rcases h with rfl|rfl <;> rcases g with g|g <;>
    simp only [Prod.mk.injEq] at g <;> unfold sameLine <;>
    obtain ⟨hi,hj⟩ := g
  all_goals
    try rw [neg_eq_iff_eq_neg] at hi hj
    rw [hi,hj]
    ring

theorem list_best (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val)
    (L : Finset (ℤ × ℤ)) :
    ∃ m : Test p, Fits m (atPlace p v x) (atPlace p v y) ∧
      ∀ u : Test p, Fits u (atPlace p v x) (atPlace p v y) →
        (u.w=0 ∨ ∃ a ∈ L, onLine u.f a) → net u ≤ net m := by
  induction L using Finset.induction_on with
  | empty =>
    obtain ⟨m,hm,hb⟩ := zero_order_best h p v
    exact ⟨_,hm,fun u hu hz => hb u hu (by simpa using hz)⟩
  | @insert a L _ ih =>
    obtain ⟨m,hm,hold⟩ := ih
    have hc : ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧
        ∀ u : Test p, Fits u (atPlace p v x) (atPlace p v y) →
        onLine u.f a → u.w ≠ 0 → net u ≤ net t := by
      by_cases ha : ∃ q : Test p, Fits q (atPlace p v x) (atPlace p v y) ∧ onLine q.f a
      · obtain ⟨q,hq,ha⟩ := ha
        obtain ⟨t,ht,hb⟩ := one_line_best h hq
        exact ⟨_,ht,fun u hu he hw => hb u hu (onLine_same ha he)
          (fun hh => hw (hu.2.2 hh).1)⟩
      · exact ⟨_,hm,fun u hu he _ => (ha ⟨u,hu,he⟩).elim⟩
    obtain ⟨t,ht,hnew⟩ := hc
    have hall (u : Test p) (hu : Fits u (atPlace p v x) (atPlace p v y))
        (hz : u.w=0 ∨ ∃ b ∈ insert a L, onLine u.f b) : net u ≤ max (net m) (net t) := by
      by_cases hw : u.w=0
      · exact (hold u hu (Or.inl hw)).trans (le_max_left _ _)
      obtain ⟨b,hb,he⟩ := hz.resolve_left hw
      rcases mem_insert.mp hb with rfl|hb
      · exact (hnew u hu he hw).trans (le_max_right _ _)
      · exact (hold u hu (Or.inr ⟨b,hb,he⟩)).trans (le_max_left _ _)
    rcases max_choice (net m) (net t) with he|he
    · exact ⟨_,hm,fun u hu hz => (hall u hu hz).trans he.le⟩
    · exact ⟨_,ht,fun u hu hz => (hall u hu hz).trans he.le⟩

theorem place_best (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val) :
    ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧ permitted t ∧
      ∀ u : Test p, Fits u (atPlace p v x) (atPlace p v y) → net u ≤ net t := by
  obtain ⟨m,hm,hb⟩ := list_best h p v shortLines
  obtain ⟨t,ht,hp,he,_⟩ := improve h hm
  refine ⟨t,ht,hp,?_⟩
  intro u hu
  obtain ⟨k,hk,hperm,hk',_⟩ := improve h hu
  refine hk'.trans ((hb k hk ?_).trans he)
  by_cases hw : k.w = 0
  · exact Or.inl hw
  rcases paid_line_mem hperm hw with a|a
  · exact Or.inr ⟨_,a,Or.inl rfl⟩
  · exact Or.inr ⟨_,a,Or.inr rfl⟩

def localTop (x y : E) (p : Nat.Primes) (v : PPlace E p.val) :=
  sSup {r | ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧ net t = r}

theorem top_attained (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val) :
    ∃ t : Test p, Fits t (atPlace p v x) (atPlace p v y) ∧ permitted t ∧
      net t = localTop x y p v ∧ ∀ u : Test p,
        Fits u (atPlace p v x) (atPlace p v y) → net u ≤ net t := by
  obtain ⟨t,ht,hp,hb⟩ := place_best h p v
  refine ⟨t,ht,hp,?_,hb⟩
  have hg : IsGreatest {r | ∃ u : Test p, Fits u (atPlace p v x) (atPlace p v y) ∧
        net u = r} (net t) := by
    refine ⟨⟨_,ht,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hb u hu
  exact hg.csSup_eq.symm

end
end Global366
#print axioms Global366.list_best
#print axioms Global366.place_best
#print axioms Global366.top_attained
