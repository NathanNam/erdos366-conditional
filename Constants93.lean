import Log93

/- The profile is specified in reciprocal frequency. Diagonal, cross and
   reflection are the finite antiderivative formulas. -/
namespace Spectral93
open Real
noncomputable section
def F (t : ℝ) := t * log t
def diagonal (x y n : ℝ) :=
  n^2 / 2 * (F y - F x - F (y-x) - (y-x)*(eulerMascheroniConstant + log (2*π)))
def cross (x y n a b m : ℝ) :=
  -(n*m)/2 * (F (b-x) - F (a-x) - F (b-y) + F (a-y))
def reflection (x y n a b m : ℝ) :=
  n*m/4 * (F (y+b) - F (x+b) - F (y+a) + F (x+a))
def C : ℝ :=
  diagonal (3/15) (4/15) 1 +
  diagonal (4/15) (12/15) 2 +
  diagonal (12/15) (15/15) 1 +
  cross (3/15) (4/15) 1 (4/15) (12/15) 2 +
  cross (3/15) (4/15) 1 (12/15) (15/15) 1 +
  cross (4/15) (12/15) 2 (12/15) (15/15) 1
def Dplus : ℝ :=
  reflection (3/15) (4/15) 1 (3/15) (4/15) 1 +
  reflection (3/15) (4/15) 1 (4/15) (12/15) 2 +
  reflection (3/15) (4/15) 1 (12/15) (15/15) 1 +
  reflection (4/15) (12/15) 2 (3/15) (4/15) 1 +
  reflection (4/15) (12/15) 2 (4/15) (12/15) 2 +
  reflection (4/15) (12/15) 2 (12/15) (15/15) 1 +
  reflection (12/15) (15/15) 1 (3/15) (4/15) 1 +
  reflection (12/15) (15/15) 1 (4/15) (12/15) 2 +
  reflection (12/15) (15/15) 1 (12/15) (15/15) 1

theorem log_three :
    (109861224:ℝ)/100000000 ≤ log (3) ∧ log (3) ≤ (109861234:ℝ)/100000000 := by
  have hl := log_lo (x:=3) (3) (287682077/1000000000) 2
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=3) (3) (1098612293/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_1 :
    (-270805025:ℝ)/100000000 ≤ log (1/15) ∧ log (1/15) ≤ (-270805015:ℝ)/100000000 := by
  have hl := log_lo (x:=1/15) (1/15) (2708050206/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=1/15) (1/15) (64538526/1000000000) 4
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_3 :
    (-160943796:ℝ)/100000000 ≤ log (1/5) ∧ log (1/5) ≤ (-160943786:ℝ)/100000000 := by
  have hl := log_lo (x:=1/5) (1/5) (1609437917/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=1/5) (1/5) (470003634/1000000000) 3
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_4 :
    (-132175588:ℝ)/100000000 ≤ log (4/15) ∧ log (4/15) ≤ (-132175578:ℝ)/100000000 := by
  have hl := log_lo (x:=4/15) (4/15) (1321755844/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=4/15) (4/15) (64538526/1000000000) 2
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_6 :
    (-91629078:ℝ)/100000000 ≤ log (2/5) ∧ log (2/5) ≤ (-91629068:ℝ)/100000000 := by
  have hl := log_lo (x:=2/5) (2/5) (916290736/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=2/5) (2/5) (470003634/1000000000) 2
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_7 :
    (-76214010:ℝ)/100000000 ≤ log (7/15) ∧ log (7/15) ≤ (-76214000:ℝ)/100000000 := by
  have hl := log_lo (x:=7/15) (7/15) (762140057/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=7/15) (7/15) (624154314/1000000000) 2
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_8 :
    (-62860870:ℝ)/100000000 ≤ log (8/15) ∧ log (8/15) ≤ (-62860860:ℝ)/100000000 := by
  have hl := log_lo (x:=8/15) (8/15) (628608664/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=8/15) (8/15) (64538526/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_9 :
    (-51082567:ℝ)/100000000 ≤ log (3/5) ∧ log (3/5) ≤ (-51082557:ℝ)/100000000 := by
  have hl := log_lo (x:=3/5) (3/5) (510825628/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=3/5) (3/5) (182321561/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_11 :
    (-31015497:ℝ)/100000000 ≤ log (11/15) ∧ log (11/15) ≤ (-31015487:ℝ)/100000000 := by
  have hl := log_lo (x:=11/15) (11/15) (310154933/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=11/15) (11/15) (382992257/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_12 :
    (-22314360:ℝ)/100000000 ≤ log (4/5) ∧ log (4/5) ≤ (-22314350:ℝ)/100000000 := by
  have hl := log_lo (x:=4/5) (4/5) (223143556/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=4/5) (4/5) (470003634/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_16 :
    (6453848:ℝ)/100000000 ≤ log (16/15) ∧ log (16/15) ≤ (6453858:ℝ)/100000000 := by
  have hl := log_lo (x:=16/15) (16/15) (628608664/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=16/15) (16/15) (64538526/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_18 :
    (18232151:ℝ)/100000000 ≤ log (6/5) ∧ log (6/5) ≤ (18232161:ℝ)/100000000 := by
  have hl := log_lo (x:=6/5) (6/5) (510825628/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=6/5) (6/5) (182321561/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_19 :
    (23638873:ℝ)/100000000 ≤ log (19/15) ∧ log (19/15) ≤ (23638883:ℝ)/100000000 := by
  have hl := log_lo (x:=19/15) (19/15) (456758407/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=19/15) (19/15) (236388783/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_24 :
    (47000358:ℝ)/100000000 ≤ log (8/5) ∧ log (8/5) ≤ (47000368:ℝ)/100000000 := by
  have hl := log_lo (x:=8/5) (8/5) (223143556/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=8/5) (8/5) (470003634/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_27 :
    (58778662:ℝ)/100000000 ≤ log (9/5) ∧ log (9/5) ≤ (58778672:ℝ)/100000000 := by
  have hl := log_lo (x:=9/5) (9/5) (105360520/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=9/5) (9/5) (587786669/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem log_30 :
    (69314714:ℝ)/100000000 ≤ log (2) ∧ log (2) ≤ (69314724:ℝ)/100000000 := by
  have hl := log_lo (x:=2) (2) (4/1000000000) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have hu := log_hi (x:=2) (2) (693147185/1000000000) 0
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu]

set_option maxHeartbeats 6000000 in
theorem dplus_nonneg : 0 ≤ Dplus := by
  norm_num [Dplus,reflection,F]
  linarith only [log_1.1, log_1.2, log_3.1, log_3.2, log_4.1, log_4.2, log_6.1, log_6.2, log_7.1, log_7.2, log_8.1, log_8.2, log_9.1, log_9.2, log_11.1, log_11.2, log_12.1, log_12.2, log_16.1, log_16.2, log_18.1, log_18.2, log_19.1, log_19.2, log_24.1, log_24.2, log_27.1, log_27.2, log_30.1, log_30.2]

set_option maxHeartbeats 6000000 in
theorem fee_bound :
    (C + Dplus + ((11:ℝ)/12 * log 2 + 4/15 * log 3)) / (4/3) ≤ -0.6435 := by
  norm_num [C, Dplus, diagonal, cross, reflection, F]
  linarith only [gamma0,log_three.2,log_two_lt_d9, log_1.1, log_1.2, log_3.1, log_3.2, log_4.1, log_4.2, log_6.1, log_6.2, log_7.1, log_7.2, log_8.1, log_8.2, log_9.1, log_9.2, log_11.1, log_11.2, log_12.1, log_12.2, log_16.1, log_16.2, log_18.1, log_18.2, log_19.1, log_19.2, log_24.1, log_24.2, log_27.1, log_27.2, log_30.1, log_30.2]

end
end Spectral93
