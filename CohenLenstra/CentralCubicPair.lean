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

def disc (s t : ℤ) := -20 * quarticOne s t * quarticTwo s t
def traceOne (s t : ℤ) := -2*(pos s t)^3 + 182*pos s t*(middle s t)^2
def traceTwo (s t : ℤ) := -2*(neg s t)^3 + 56*neg s t*(middle s t)^2
def normPlus (s t : ℤ) := (5*s^2 + 9*t^2)^2
def tracePlus (s t : ℤ) := -250*s^6 - 1250*s^4*t^2 - 12150*s^2*t^4 + 1458*t^6
def normMinus (s t : ℤ) := 125*s^4 - 1150*s^2*t^2 + 405*t^4
def traceMinus (s t : ℤ) := -22500*s^5*t - 117000*s^3*t^3 + 35100*s*t^5
def coordMinus (s t : ℤ) := 5*t^2 - 25*s^2

/-- Coefficientwise equality of a cube and a triple product with W² = D. -/
def cubeProduct (D j₁ y₁ j₂ y₂ z y r k : ℤ) : Prop :=
  r^3 + 3*r*k^2*D = (j₁*j₂+D*y₁*y₂)*z + D*(j₁*y₂+j₂*y₁)*y ∧
  3*r^2*k + k^3*D = (j₁*j₂+D*y₁*y₂)*y + (j₁*y₂+j₂*y₁)*z

theorem complete_plane_norms (s t : ℤ) :
    (tracePlus s t)^2 - disc s t*(2*s*t)^2 = 4*(normPlus s t)^3 ∧
    (traceMinus s t)^2 - disc s t*(coordMinus s t)^2 = 4*(normMinus s t)^3 := by
  unfold tracePlus disc quarticOne quarticTwo normPlus traceMinus coordMinus normMinus
  constructor <;> ring

theorem complete_plane_products (s t : ℤ) :
    cubeProduct (disc s t) (traceOne s t) (-7*middle s t) (traceTwo s t) (2*middle s t)
      (tracePlus s t) (2*s*t)
      (2*(-125*s^6+725*s^4*t^2+44145*s^2*t^4-6561*t^6)) (-16*s*t) ∧
    cubeProduct (disc s t) (traceOne s t) (-7*middle s t) (traceTwo s t) (-2*middle s t)
      (traceMinus s t) (coordMinus s t)
      (-6000*s^5*t+132000*s^3*t^3-19440*s*t^5) (5*s^2+9*t^2) := by
  unfold cubeProduct disc quarticOne quarticTwo traceOne traceTwo pos neg middle
    tracePlus traceMinus coordMinus
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

def largeRoot (r : ℚ) := 16/5 * (3-r) * (1+r)^3
def smallRoot (r : ℚ) := 16/5 * (3+r) * (1-r)^3
def shift (r : ℚ) := 36/5 * (1-8*r^2+28*r^4)

/-- Hessian discriminant of the cubic with coefficients (-5u, bv, u, ev). -/
def pencilDiscriminant (b e u v : ℚ) :=
  ((b+5*e)*u*v)^2 - 4*((b*v)^2+5*u^2)*(u^2-b*e*v^2)

theorem variable_pencil_factorization (r u v : ℚ) :
    pencilDiscriminant (4*(1-r^2)) ((4*r^2-36)/5) u v =
      -20*(u^2-largeRoot r*v^2)*(u^2-smallRoot r*v^2) ∧
    pencilDiscriminant (32*r^2-2) ((18-32*r^2)/5) u v =
      -20*(u^2-(largeRoot r-shift r)*v^2)*(u^2-(smallRoot r-shift r)*v^2) := by
  unfold pencilDiscriminant largeRoot smallRoot shift
  constructor <;> ring

theorem variable_conic_substitution (k x y : ℚ) :
    (x^2+k*y^2)^2-(x^2-k*y^2)^2 = k*(2*x*y)^2 := by ring

theorem variable_real_root_ratio (u v p k : ℝ)
    (hs : (u+v)^2 = 4*p) (hp : u*v = k) : (u-v)^2 = 4*(p-k) := by
  linear_combination hs - 4*hp

theorem conductor_ratio_difference (a b : ℚ) :
    (36-4*b)*(18-32*a) - (36-4*a)*(18-32*b) = 1080*(b-a) := by ring

end Syxtek.CohenLenstra.CentralCubicPair
