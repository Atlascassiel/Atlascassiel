import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.FixedPrimeTorus

variable {R : Type*} [CommRing R]

def delta (a b : R) : R :=
  (a ^ 2 + 3 * b ^ 2) ^ 2 - 8 * a * (a ^ 2 - 9 * b ^ 2) +
    18 * (a ^ 2 + 3 * b ^ 2) - 27

/-- The discriminant of the cubic in the rational coordinate. -/
theorem cubic_discriminant (a b : R) :
    (a - 3) ^ 2 * (3 * b) ^ 2 - 4 * b * (3 * b) ^ 3 -
      4 * (a - 3) ^ 3 * (3 * (a + 1)) - 27 * b ^ 2 * (3 * (a + 1)) ^ 2 +
      18 * b * (a - 3) * (3 * b) * (3 * (a + 1)) = -12 * delta a b := by
  unfold delta
  ring

/-- Change from the norm-one torus to the rational cubic coordinate. -/
theorem cubic_chart (a b x s : R) (hs : s ^ 2 = -3) :
    (x+s)^3 - (a+b*s)*(x+s)^2*(x-s) + (a-b*s)*(x+s)*(x-s)^2 - (x-s)^3 =
      -2*s*(b*x^3 + (a-3)*x^2 + 3*b*x + 3*(a+1)) := by
  linear_combination 2*s*(1+a+b*x)*hs

/-- The numerator and denominator for multiplication by three on the torus. -/
theorem cube_chart (x s : R) (hs : s ^ 2 = -3) :
    (x+s)^3 = x*(x^2-9) + s*(3*(x^2-1)) := by
  linear_combination (3*x+s)*hs

/-- A triple root at a primitive cube root forces a fixed bad prime. -/
theorem triple_obstruction (r s b : R) (hs : s^2 = -3) (hr : r^2+r+1 = 0)
    (h : 2*b*s = 3*(r-r^2)) : 3*(4*b^2-9) = 0 := by
  have hsq := congrArg (fun t : R => t^2) h
  linear_combination 4*b^2*hs - hsq - 9*(r^2-3*r+3)*hr

end Syxtek.CohenLenstra.FixedPrimeTorus
