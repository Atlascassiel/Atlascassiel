module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.LongProducts

variable {R : Type*} [CommRing R]

abbrev disc (v a b c x y z : R) : R :=
  (x^3*b*c+y^3*a*c+z^3*a*b)^2 - 6*v^2*x*y*z*(x^3*b*c+y^3*a*c+z^3*a*b)
  - 4*(a*b*c-v^3)*(x^3*y^3*c+x^3*z^3*b+y^3*z^3*a)
  + 3*v*x^2*y^2*z^2*(4*a*b*c-v^3)

/-- On z = 0, y = 1 the square of the half-derivative in x^3
differs from the discriminant polynomial times a square by a unit at good primes. -/
theorem separable_slice (v a b c x : R) :
    ((b*c)^2*x^3+a*b*c^2-2*c*(a*b*c-v^3))^2
      - (b*c)^2*disc v a b c x 1 0 = -4*c^2*(a*b*c-v^3)*v^3 := by ring

abbrev rescaled (t v a b c x y z : R) : R :=
  (t^2*x^3*b*c+y^3*a*c+z^3*a*b)^2
  - 6*t^2*v^2*x*y*z*(t^2*x^3*b*c+y^3*a*c+z^3*a*b)
  - 4*(a*b*c-t^2*v^3)*(t^2*x^3*y^3*c+t^2*x^3*z^3*b+y^3*z^3*a)
  + 3*t^2*v*x^2*y^2*z^2*(4*a*b*c-t^2*v^3)

/-- Scaling the three entries that vanish in the exceptional chart. -/
theorem exceptional_scaling (t v a b c x y z : R) :
    disc (t*v) (t*a) b c (t*x) y z = t^2*rescaled t v a b c x y z := by ring

theorem exceptional_residue (v a b c x y z : R) :
    rescaled 0 v a b c x y z = a^2*(c*y^3-b*z^3)^2 := by ring

abbrev traceRow (v a x A B C : R) : R := v^2*A^2 - x^2*A - a^2*B*C

/-- Along one lifting coordinate the final term vanishes on a valid direction.
This leaves the nonzero quadratic coefficient 3*v^4*x^4 at primes above 3. -/
theorem trace_lift (v a x y z A B C t : R) :
    traceRow v a x (A-2*v*x^2*t) (B+v*y^2*t) (C+v*z^2*t) =
    traceRow v a x A B C +
      t*(-4*v^3*x^2*A+2*v*x^4-a^2*v*(y^2*C+z^2*B)) +
      3*v^4*x^4*t^2 - v^2*t^2*(a*y*z-v*x^2)*(a*y*z+v*x^2) := by ring

end Syxtek.CohenLenstra.LongProducts

#print axioms Syxtek.CohenLenstra.LongProducts.separable_slice
#print axioms Syxtek.CohenLenstra.LongProducts.exceptional_scaling
#print axioms Syxtek.CohenLenstra.LongProducts.exceptional_residue
#print axioms Syxtek.CohenLenstra.LongProducts.trace_lift
