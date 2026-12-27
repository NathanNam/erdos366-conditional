import GridCap
import GridLog
import GridConcave

/-! A finite set of net values at each place. No implementation of
a decision procedure for comparing the real values is assumed. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

variable {x y : E} {S : Finset Nat.Primes} {T : Family E}
variable {X Y : ℂ_[p]}

def mesh : ℕ := 2^20

def BoxLocal (X Y : ℂ_[p]) (t : Test p) :=
  Fits t X Y ∧ permitted t ∧ t.middle = false ∧
    ∃ k : ℕ, k < 2^42 ∧ t.w = (k:ℝ)/mesh

def boxValues (X Y : ℂ_[p]) := {a : ℝ | ∃ t, BoxLocal X Y t ∧ net t = a}

private def Key (X Y : ℂ_[p]) (i : (ℤ × ℤ) × ℕ) (a : ℝ) : Prop :=
  ∃ t, BoxLocal X Y t ∧ t.w = (i.2:ℝ)/mesh ∧
    (t.w ≠ 0 → onLine t.f i.1) ∧ net t = a

private theorem key_unique {i : (ℤ × ℤ) × ℕ} {a b : ℝ}
    (ha : Key X Y i a) (hb : Key X Y i b) : a=b := by
  obtain ⟨t,⟨ht,_,hm,_⟩,hw,ho,rfl⟩ := ha
  obtain ⟨u,⟨hu,_,hn,_⟩,hz,he,rfl⟩ := hb
  have hw' := hw.trans hz.symm
  by_cases h : t.w = 0
  · exact zero_order_eq ht hu h (hw'.symm.trans h) (hm.trans hn.symm)
  have hs := onLine_same (ho h) (he (fun h' => h (hw'.trans h')))
  rw [net,net,fitted_direct ht,fitted_direct hu,hw',basisSameFn (prism p) ht hu hs,same_height hs]

private def keyValue (X Y : ℂ_[p]) (i : (ℤ × ℤ) × ℕ) : ℝ :=
  if h : ∃ a, Key X Y i a then h.choose else 0

def gridList (X Y : ℂ_[p]) : Finset ℝ :=
  ((shortLines ×ˢ range (2^42)).image (keyValue X Y)).filter (· ∈ boxValues X Y)

theorem gridList_card (X Y : ℂ_[p]) : (gridList X Y).card ≤ 12*2^42 := by
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  rw [card_product,shortLines_card,card_range]

theorem mem_gridList {a : ℝ} : a ∈ gridList X Y ↔ a ∈ boxValues X Y := by
  rw [gridList,mem_filter,and_iff_right_iff_imp]
  rintro ⟨t,ht,rfl⟩
  obtain ⟨k,hk,hw⟩ := ht.2.2.2
  obtain ⟨l,hl,ho⟩ : ∃ l ∈ shortLines, (t.w ≠ 0 → onLine t.f l) := by
    by_cases h : t.w=0
    · exact ⟨(0,1),by decide,fun h' => (h' h).elim⟩
    rcases paid_line_mem ht.2.1 h with a|a
    · exact ⟨_,a,fun _ => Or.inl rfl⟩
    · exact ⟨_,a,fun _ => Or.inr rfl⟩
  refine mem_image.mpr ⟨(l,k),mem_product.mpr ⟨hl,mem_range.mpr hk⟩,?_⟩
  have h : Key X Y (l,k) (net t) := ⟨t,ht,hw,ho,rfl⟩
  have he : ∃ a, Key X Y (l,k) a := ⟨_,h⟩
  rw [keyValue,dite_eq_left he]
  exact key_unique he.choose_spec h

def gridMax (X Y : ℂ_[p]) : ℝ := sSup (boxValues X Y)

theorem grid_greatest (h : Nonrational x y) (p : Nat.Primes) (v : PPlace E p.val) :
    ∃ t, BoxLocal (atPlace p v x) (atPlace p v y) t ∧
      net t = gridMax (atPlace p v x) (atPlace p v y) ∧
      ∀ u, BoxLocal (atPlace p v x) (atPlace p v y) u → net u ≤ net t := by
  obtain ⟨b,hb,hz⟩ := fitted_zero h p v
  let t := chooseWeight b 0
  have H : BoxLocal (atPlace p v x) (atPlace p v y) t :=
    ⟨⟨hb.1,le_rfl,by simp [t,chooseWeight]⟩,.inl rfl,rfl,0,by decide,by simp [t,chooseWeight]⟩
  obtain ⟨a,ha,hg⟩ := exists_max_image (gridList (atPlace p v x) (atPlace p v y)) id
    ⟨net t,mem_gridList.mpr ⟨t,H,rfl⟩⟩
  have H' : IsGreatest (boxValues (atPlace p v x) (atPlace p v y)) a :=
    ⟨mem_gridList.mp ha,fun _ he => hg _ (mem_gridList.mpr he)⟩
  obtain ⟨u,hu,rfl⟩ := H'.1
  exact ⟨u,hu,H'.csSup_eq.symm,fun _ hv => H'.2 ⟨_,hv,rfl⟩⟩

def BoxFamily (S : Finset Nat.Primes) (x y : E) (T : Family E) :=
  ∀ p ∈ S, ∀ v, BoxLocal (atPlace p v x) (atPlace p v y) (T p v)

def boxSum (S : Finset Nat.Primes) (x y : E) :=
  ∑ p ∈ S, ∑ v : PPlace E p.val, v.place.weight * gridMax (atPlace p v x) (atPlace p v y)

theorem grid_maximum (h : Nonrational x y) (S : Finset Nat.Primes) :
    ∃ T : Family E, BoxFamily S x y T ∧ gain S T = boxSum S x y ∧
      ∀ U : Family E, BoxFamily S x y U → gain S U ≤ gain S T := by
  choose T ht using (grid_greatest h)
  refine ⟨T,fun p _ v => (ht p v).1,?_,?_⟩
  · exact sum_congr rfl (fun p _ => sum_congr rfl (fun v _ =>
      congrArg (_ * ·) (ht p v).2.1))
  · intro U hu
    exact sum_le_sum fun p hp => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left ((ht p v).2.2 _ (hu p hp v)) (Place.weight_pos v.place).le

end
end Global366

#print axioms Global366.mem_gridList
#print axioms Global366.gridList_card
#print axioms Global366.grid_maximum
