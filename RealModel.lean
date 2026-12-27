module
public import OAI.NumberTheory.Beal.Jets.FontaineBase
import all OAI.NumberTheory.Beal.Jets.FontaineWitt

namespace Global366
open OAI.NumberTheory.Beal.Jets
public noncomputable def prism (p : Nat.Primes) : Fontaine p := WittBuild.model p
#print axioms prism
end Global366
