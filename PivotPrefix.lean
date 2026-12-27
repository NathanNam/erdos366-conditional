import PivotSchedule

/-! The whole first-phase prefix on the original columns. Every
state is a parametrization of the simultaneous kernel, with a
formula for the original, undivided row in every slot. -/
namespace Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets PivotMean
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} {A ι : Type} [CommRing A]
variable (P : ι → Point p A) (n : ℕ) (S : ι → Quad A)

def mat (n : ℕ) (R : Quad A) := rho n R.a R.b R.c R.d

def prefixKernel (k : ι → ℕ) (u : ℕ → A) : Prop :=
  ∀ i, ∀ r ≤ n, (P i).ξ^(r*k i) ∣ applyRow n (mat n (S i)) r u

structure Chart (T : ι → Quad A) (k : ι → ℕ) where
  map : (ℕ → A) → ℕ → A
  inj : Function.Injective map
  onto : ∀ u, prefixKernel P n S k u → ∃ v, map v = u
  eqn : ∀ i, ∀ r ≤ n, ∀ v, applyRow n (mat n (S i)) r (map v) =
    (P i).ξ^(r*k i)*applyRow n (mat n (T i)) r v

namespace Chart
variable {P n S} {T : ι → Quad A} {k : ι → ℕ}

def start (P : ι → Point p A) (n : ℕ) (S : ι → Quad A) : Chart P n S S 0 where
  map := id
  inj := Function.injective_id
  onto u _ := ⟨u,rfl⟩
  eqn _ _ _ _ := by simp

theorem valid (C : Chart P n S T k) (v : ℕ → A) : prefixKernel P n S k (C.map v) :=
  fun i r hr => ⟨_,C.eqn i r hr v⟩

theorem rows (C : Chart P n S T k) (i : ι) (r : ℕ) (hr : r ≤ n) (v : ℕ → A) :
    applyRow n (mat n (S i)) r (C.map v) = applyRow n
      (residual (P i) n (k i) (T i).a (T i).b (T i).c (T i).d) r v := by
  rw [C.eqn i r hr,row_remove]
  rfl

variable [DecidableEq ι]
def bump (k : ι → ℕ) (i j : ι) := k j + if j=i then 1 else 0

theorem step (C : Chart P n S T k) (i : ι) (hd : (P i).θ (T i).det ≠ 0) :
    Nonempty (Chart P n S (update P T i) (bump k i)) := by
  obtain ⟨H,_,hb,hker⟩ := update_basis P T i hd
  let G := transform n (H.a*(P i).ξ) H.b (H.c*(P i).ξ) H.d
  have hG (u : ℕ → A) :
      (∀ r ≤ n, (P i).ξ^(r*(k i+1)) ∣ applyRow n (mat n (S i)) r (C.map u)) ↔
      ∃! v, G v = u := by
    rw [← show (∀ r ≤ n, (P i).ξ^(r*(k i+1)) ∣ applyRow n
      (residual (P i) n (k i) (T i).a (T i).b (T i).c (T i).d) r u) ↔
      ∃! v, G v = u from hker n (k i) u]
    exact forall_congr' fun r => forall_congr' fun hr => by rw [C.rows i r hr]
  have he (j : ι) (r : ℕ) (hr : r ≤ n) (u : ℕ → A) :
      applyRow n (mat n (S j)) r (C.map (G u)) =
      (P j).ξ^(r * bump k i j)*applyRow n (mat n (update P T i j)) r u := by
    let X := H.scale (P i).ξ
    have e : applyRow n (mat n (T j)) r (G u) =
        applyRow n (mat n ((T j).compose X)) r u :=
      (apply_change n r (T j).a (T j).b (T j).c (T j).d X.a X.b X.c X.d hr u).symm
    rw [C.eqn j r hr,e,show X = H.scale (P i).ξ from rfl,← hb j]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl,bump,ite_eq_left rfl]
      let R := update P T i i
      have hl : mat n (R.liftRow (P i).ξ) = residual (P i) n 1 R.a R.b R.c R.d := by
        simp [residual,mat,Quad.liftRow]
      rw [hl,row_remove,Nat.mul_add,pow_add,mul_assoc]
      rfl
    · simp [bump,hj,Quad.liftRow,mat]
  refine ⟨⟨C.map ∘ G,?_,?_,he⟩⟩
  · intro x y h
    have hxy : G x = G y := C.inj h
    have hu := (hG (G y)).mp (fun r hr => ⟨_,by simpa only [bump,ite_true] using he i r hr y⟩)
    exact hu.unique hxy rfl
  · intro u hu
    obtain ⟨w,rfl⟩ := C.onto u (fun j r hr =>
      (pow_dvd_pow _ (Nat.mul_le_mul_left r (Nat.le_add_right _ _))).trans (hu j r hr))
    obtain ⟨v,hv,_⟩ := (hG w).mp (by simpa only [bump,ite_true] using hu i)
    exact ⟨v,congrArg C.map hv⟩
variable [Fintype ι] (D : Data ι) (W : ι → A)

theorem walk_all (hc : Contacts P D) (C : Chart P n S T k)
    (h : Sound P D W T (fun j => (k j:ℝ))) (L : List ι) :
    Nonempty (Chart P n S (endState P T L) (fun j => k j + L.count j)) := by
  induction L generalizing k T with
  | nil => simpa [endState] using (Nonempty.intro C)
  | cons i L ih =>
    obtain ⟨C'⟩ := C.step i (h i).ne
    have hh : Sound P D W (update P T i) (fun j => (bump k i j:ℝ)) := by
      have e : (fun j => (bump k i j:ℝ)) = inc (fun j => (k j:ℝ)) i := by
        funext j
        by_cases hj : j=i <;> simp [inc,bump,hj]
      rw [e]
      exact sound_update P D W hc T _ h i
    have e : (fun j => k j + (i::L).count j) = fun j => bump k i j + L.count j := by
      funext j
      by_cases hj : j=i <;> simp [bump,hj,Ne.symm]
      omega
    rw [e,endState]
    exact ih C' hh

theorem whole (hc : Contacts P D) (h : ∀ i, VExact p.val ((P i).θ (S i).det)
    (2*weight P W i)) (L : List ι) (n : ℕ) :
    Nonempty (Chart P n S (endState P S L) (fun j => L.count j)) := by
  have hh : Sound P D W S (fun _ => ((0:ℕ):ℝ)) := by
    simp only [Nat.cast_zero]
    exact initial P D W S h
  simpa using walk_all D W hc (start P n S) hh L

end Chart
end
end Global366.SymStep
#print axioms Global366.SymStep.Chart.step
#print axioms Global366.SymStep.Chart.whole
