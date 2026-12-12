module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.FrequencyAverage

variable {R : Type*} [CommRing R]

/-- A two-row minor of the split forms on two scaled lattice vectors. -/
theorem split_minor (r x y z X Y Z : R) :
    (x+r*y-(1+r)*z)*(X-(1+r)*Y+r*Z) -
    (x-(1+r)*y+r*z)*(X+r*Y-(1+r)*Z) =
    -(1+2*r)*((y*Z-z*Y)+(z*X-x*Z)+(x*Y-y*X)) := by ring

/-- Extract a normal quadratic by summing the three products.
The final summand disappears for a primitive cube root r. -/
theorem normal_quadratic (r x y z : R) :
    (x+y+z)*(x+r*y-(1+r)*z)+(x+y+z)*(x-(1+r)*y+r*z) +
    (x+r*y-(1+r)*z)*(x-(1+r)*y+r*z) =
    3*(x^2-y*z)-(r^2+r+1)*(y-z)^2 := by ring

/-- Undo the diagonal scaling of the two-by-two minors, without division. -/
theorem undo_scaling (a b c x y z : R) :
    a^2*((b*c*x)^2-(a*c*y)*(a*b*z)) =
    (a*b*c)*((a*b*c)*x^2-a^3*y*z) := by ring

/-- If all three quadratic normal values vanish, a nonzero normal with
three nonzero entries forces the original modulus to be zero. -/
theorem normal_product (j t a b w x y z : R) :
    (t*w^3-j*a*b)*x^2*y^2*z^2 =
    (t*w*x^2-j*y*z)*(w*y^2)*(w*z^2) +
    (j*y*z)*(w*y^2-a*x*z)*(w*z^2) +
    (j*y*z)*(a*x*z)*(w*z^2-b*x*y) := by ring

/-- Replace the coefficient-dependent multiplier by one independent of a,b. -/
theorem fixed_multiplier (j t a b z : R) :
    9*j^4*t^6*z^13 - (j*b)^4*(9*a^4*j^4*t^2*z) =
    -9*j^4*t^2*z*(j*a*b-t*z^3)*((j*a*b)^2+(t*z^3)^2)*(j*a*b+t*z^3) := by ring

end Syxtek.CohenLenstra.FrequencyAverage

#print axioms Syxtek.CohenLenstra.FrequencyAverage.split_minor
#print axioms Syxtek.CohenLenstra.FrequencyAverage.normal_quadratic
#print axioms Syxtek.CohenLenstra.FrequencyAverage.undo_scaling
#print axioms Syxtek.CohenLenstra.FrequencyAverage.normal_product
#print axioms Syxtek.CohenLenstra.FrequencyAverage.fixed_multiplier
