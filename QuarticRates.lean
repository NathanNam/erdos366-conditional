import Finish93
import QuarticRoots



namespace FourPair
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def shortRate (e : ℕ) : ℝ :=
  if e=4 then 0.59795 else if e=5 then 0.6146 else if e=6 then 0.6236 else 0.62898

def longRate (e : ℕ) : ℝ := if e=3 then 0.23479 else 0.2622

def bonus (U : ℕ) : ℝ := if Even U then 1.19 else 0

def localRate (U T : ℕ) (p : Nat.Primes) : ℝ :=
  let e := U.factorization p.val
  let f := T.factorization p.val
  (e * shortRate e + f * longRate f + (if p.val = 2 then bonus U else 0))/4 -
     (if p.val = 3 then 1 else 0)

end
end FourPair
