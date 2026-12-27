import Kernels93
import QuarticProfile

/-! The constant-mark archimedean terms of the absolute spectral
    inequality, equations E1same and E1opposite, for the orders 1,2,1.
    Under r = 1/u the measures become dr and dr/r. For r < t the
    two kernels against dr dt become 1/(t-r) and 1/(r+t). -/
namespace Global366
open Real Spectral93
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def Rsource : ℝ :=
  (∫ _ in (1/5:ℝ)..4/15, (1:ℝ)) + 2*(∫ _ in (4/15:ℝ)..4/5, (1:ℝ)) +
    (∫ _ in (4/5:ℝ)..1, (1:ℝ))

def Bsource : ℝ :=
  (∫ r in (1/5:ℝ)..4/15, r⁻¹) + 2*(∫ r in (4/15:ℝ)..4/5, r⁻¹) +
    (∫ r in (4/5:ℝ)..1, r⁻¹)

def diagonalSource (x y n : ℝ) :=
  n^2/2 * (y-x) * (entropy (y/x) - (eulerMascheroniConstant + log (2*π)))

def crossSource (x y n a b m : ℝ) :=
  -(n*m)/2 * (∫ t in a..b, ∫ r in x..y, (t-r)⁻¹)

def reflectionSource (x y n a b m : ℝ) :=
  n*m/4 * (∫ t in a..b, ∫ r in x..y, (r+t)⁻¹)

/-- All marks coincide, so every unordered cross term uses sign +1
    inside the sum subtracted in E1same. -/
def Csource : ℝ :=
  diagonalSource (3/15) (4/15) 1 +
  diagonalSource (4/15) (12/15) 2 +
  diagonalSource (12/15) (15/15) 1 +
  crossSource (3/15) (4/15) 1 (4/15) (12/15) 2 +
  crossSource (3/15) (4/15) 1 (12/15) (15/15) 1 +
  crossSource (4/15) (12/15) 2 (12/15) (15/15) 1

/-- Positive reflection on the full square, including diagonal blocks. -/
def Dsource : ℝ :=
  reflectionSource (3/15) (4/15) 1 (3/15) (4/15) 1 +
  reflectionSource (3/15) (4/15) 1 (4/15) (12/15) 2 +
  reflectionSource (3/15) (4/15) 1 (12/15) (15/15) 1 +
  reflectionSource (4/15) (12/15) 2 (3/15) (4/15) 1 +
  reflectionSource (4/15) (12/15) 2 (4/15) (12/15) 2 +
  reflectionSource (4/15) (12/15) 2 (12/15) (15/15) 1 +
  reflectionSource (12/15) (15/15) 1 (3/15) (4/15) 1 +
  reflectionSource (12/15) (15/15) 1 (4/15) (12/15) 2 +
  reflectionSource (12/15) (15/15) 1 (12/15) (15/15) 1

def Asource : ℝ := Csource + Dsource

theorem Rsource_eq : Rsource = Profile366.mass := by
  simp only [Rsource,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  exact mass_R

theorem Bsource_eq : Bsource = Real.log 15 := mass_B

theorem Csource_eq : Csource = Spectral93.C := by
  simp (disch := norm_num) only [Csource,diagonalSource,crossSource,
    diagonal_eq,cross_integral,Spectral93.C]

theorem Dsource_eq : Dsource = Spectral93.Dplus := by
  simp (disch := norm_num) only [Dsource,reflectionSource,reflection_integral,Spectral93.Dplus]

theorem Asource_eq : Asource = Spectral93.C + Spectral93.Dplus := by
  rw [Asource,Csource_eq,Dsource_eq]

end
end Global366
#print axioms Global366.Rsource_eq
#print axioms Global366.Bsource_eq
#print axioms Global366.Csource_eq
#print axioms Global366.Dsource_eq
#print axioms Global366.Asource_eq
