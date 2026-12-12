module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.CubicSwitch

variable {R : Type*} [CommRing R]

/-- The trace of a cube root and its partner solves the required cubic. -/
theorem cardano (a b : R) :
    (-(a+b))^3 - 3*(a*b)*(-(a+b)) = -(a^3+b^3) := by ring

/-- The two discriminants have ratio -27 times a square. -/
theorem discriminants (s t : R) :
    -4*(-3*s)^3-27*(s*t)^2 = -27*s^2*(t^2-4*s) := by ring

/-- With omega^2 + omega + 1 = 0, this gives the trace-dual lattice. -/
theorem trace_pairing (r k x y : R) :
    2*((r-k)*x-(-r-2*k)*y) -
      ((r-k)*y+(-r-2*k)*x-(-r-2*k)*y) = 3*(r*x+k*y) := by ring

/-- The factor of three in the norm turns 27 into 9 in the dual congruence. -/
theorem trace_norm (r k : R) :
    (r-k)^2-(r-k)*(-r-2*k)+(-r-2*k)^2 = 3*(r^2+r*k+k^2) := by ring

/-- Multiplication in the basis (1, omega) respects the quadratic norm. -/
theorem mul_norm (x y r k : R) :
    (x*r-y*k)^2 - (x*r-y*k)*(x*k+y*r-y*k) + (x*k+y*r-y*k)^2 =
    (x^2-x*y+y^2)*(r^2-r*k+k^2) := by ring

end Syxtek.CohenLenstra.CubicSwitch

#print axioms Syxtek.CohenLenstra.CubicSwitch.cardano
#print axioms Syxtek.CohenLenstra.CubicSwitch.discriminants
#print axioms Syxtek.CohenLenstra.CubicSwitch.trace_pairing
#print axioms Syxtek.CohenLenstra.CubicSwitch.trace_norm
#print axioms Syxtek.CohenLenstra.CubicSwitch.mul_norm
