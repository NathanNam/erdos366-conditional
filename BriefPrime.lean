import TraceMajorant

/-! A lower bound on the finite prime contribution for cutoff 192.
A term with exponent i uses q = p^i and the quotient j/q in ℕ. -/
namespace Global366.PrimeTrace
set_option autoImplicit false
set_option maxHeartbeats 1500000

def d (j : ℕ) : ℕ := if j % 6 = 0 then 0 else if j % 6 = 5 then 2 else 1

def primes : List ℕ := (List.range 192).filter fun p => decide p.Prime

def exps (p : ℕ) : List ℕ := [1,2,3,4,5,6,7].filter fun i => p^i < 192

def cells (q : ℕ) : List ℕ := List.range' q (192-q)

def cellNat (v q j : ℕ) : ℕ :=
  v * 10^10 * d j * d (j/q) / (j*(j+1))

def lower (lo : ℕ → ℕ) : ℕ :=
  (primes.map (fun p =>
    ((exps p).map (fun i =>
      ((cells (p^i)).map (cellNat (lo p) (p^i))).sum)).sum)).sum

theorem d_eq_level (j : ℕ) : (d j : ℤ) = Trace.level j := by
  unfold d Trace.level
  split_ifs <;> omega

theorem mem_primes (p : ℕ) : p ∈ primes ↔ p < 192 ∧ p.Prime := by
  simp [primes]

theorem mem_exps {p : ℕ} (hp : p.Prime) (i : ℕ) :
    i ∈ exps p ↔ 1 ≤ i ∧ p^i < 192 := by
  have hi : p^i < 192 → i < 8 := by
    intro h
    by_contra! h8
    have hg : 2^8 ≤ p^i :=
      (Nat.pow_le_pow_left hp.two_le 8).trans (Nat.pow_le_pow_right hp.pos h8)
    omega
  simp [exps]
  omega

theorem mem_cells (q j : ℕ) : j ∈ cells q ↔ q ≤ j ∧ j < 192 := by
  simp only [cells,List.mem_range',one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨j-q,by omega,by omega⟩

theorem primes_nodup : primes.Nodup :=
  List.nodup_range.filter _

theorem exps_nodup (p : ℕ) : (exps p).Nodup :=
  List.Nodup.filter _ (by decide)

theorem cells_nodup (q : ℕ) : (cells q).Nodup :=
  List.nodup_range'

noncomputable def cell (v : ℝ) (q j : ℕ) : ℝ :=
  v * d j * d (j/q) / ((j:ℝ)*(j+1))

noncomputable def cost (logp : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primes.toFinset, ∑ i ∈ (exps p).toFinset,
    ∑ j ∈ (cells (p^i)).toFinset, cell (logp p) (p^i) j

private theorem cell_bound {w : ℕ} {v : ℝ} (h : (w:ℝ) / 10^10 ≤ v) (q j : ℕ) :
    (cellNat w q j : ℝ) / 10^20 ≤ cell v q j := by
  by_cases hj : j = 0
  · simp [cellNat,cell,hj]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
  have H : (cellNat w q j : ℝ) * ((j:ℝ) * (j + 1)) ≤
      (w:ℝ) * 10^10 * d j * d (j/q) := by
    exact_mod_cast Nat.div_mul_le_self (w * 10^10 * d j * d (j/q)) (j*(j+1))
  unfold cell
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  have h' := (div_le_iff₀ (by norm_num : (0:ℝ) < 10^10)).mp h
  have H' := mul_le_mul_of_nonneg_right h'
    (show (0:ℝ) ≤ 10^10 * d j * d (j/q) by positivity)
  linarith only [H,H']

private theorem sum_bound {L : List ℕ} (hn : L.Nodup) {f : ℕ → ℕ} {g : ℕ → ℝ}
    (h : ∀ n ∈ L, (f n:ℝ) / 10^20 ≤ g n) :
    ((L.map f).sum:ℝ) / 10^20 ≤ ∑ n ∈ L.toFinset, g n := by
  rw [List.sum_toFinset _ hn]
  clear hn
  induction L with
  | nil => simp
  | cons n L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add (h n (by simp)) (ih (fun m hm => h m (List.mem_cons_of_mem _ hm)))

theorem lower_bound (lo : ℕ → ℕ)
    (h : ∀ n : ℕ, 0 < n → n ≤ 384 → (lo n : ℝ) / 10^10 ≤ Real.log n) :
    (lower lo : ℝ) / 10^20 ≤ cost (fun p => Real.log p) := by
  unfold lower cost
  refine sum_bound primes_nodup ?_
  intro p hp
  obtain ⟨hlt,hp⟩ := (mem_primes p).mp hp
  refine sum_bound (exps_nodup p) ?_
  intro i _
  refine sum_bound (cells_nodup (p^i)) ?_
  intro j _
  exact cell_bound (h p hp.pos (by omega)) (p^i) j

example : 0 < lower (fun _ => 10^10) := by decide +kernel

theorem unit_check : lower (fun _ => 10^10) = 250490914421186458297 := by
  decide +kernel

#print axioms d_eq_level
#print axioms mem_primes
#print axioms mem_exps
#print axioms mem_cells
#print axioms lower_bound
#print axioms unit_check

end Global366.PrimeTrace
