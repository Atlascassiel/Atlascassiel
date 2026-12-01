import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two quadratic families of binary cubics with a common octic discriminant. -/
namespace Syxtek.CohenLenstra.CentralCubicPair

def pos (s t : ℤ) := 5*s^2 + 27*t^2
def neg (s t : ℤ) := 5*s^2 - 27*t^2
def middle (s t : ℤ) := 10*s*t
def quarticOne (s t : ℤ) := 25*s^4 + 130*s^2*t^2 + 729*t^4
def quarticTwo (s t : ℤ) := 25*s^4 - 2430*s^2*t^2 + 729*t^4

def determinant (a b c e : ℤ) := (b*c-a*e)^2-4*(b^2-a*c)*(c^2-b*e)

/-- These identities verify divisibility of every generator of the ideal cube. -/
theorem cubic_ideal_products (A B C E : ℤ) :
    A*(C^2-B*E)-B*(B*C-A*E) = -(B^2-A*C)*C ∧
    C*(B*C-A*E)-B*(C^2-B*E) = (B^2-A*C)*E := by
  constructor <;> ring

/-- Two genuinely different cubic pencils agree after a quadratic substitution. -/
theorem common_octic_discriminant (s t : ℤ) :
    determinant (-5*pos s t) (3*middle s t) (pos s t) (-7*middle s t) =
      -20*quarticOne s t*quarticTwo s t ∧
    determinant (-5*neg s t) (6*middle s t) (neg s t) (2*middle s t) =
      -20*quarticOne s t*quarticTwo s t := by
  unfold determinant pos neg middle quarticOne quarticTwo
  constructor <;> ring

/-- After swapping the basis, the two leading Hessian coefficients are distinct. -/
theorem central_least_norm_gap (s t : ℤ) :
    5*((pos s t)^2+21*(middle s t)^2-((neg s t)^2-12*(middle s t)^2)) =
      192*(middle s t)^2 := by
  unfold pos neg middle
  ring

/-- The pencil with the real branch points has root cross-ratio four fifths. -/
theorem quartic_root_ratio (u v : ℝ) (hs : u^2+v^2 = 486/5) (hp : u*v = 27/5) :
    5*(u-v)^2 = 4*(u+v)^2 := by
  linear_combination hs - 18*hp

end Syxtek.CohenLenstra.CentralCubicPair
