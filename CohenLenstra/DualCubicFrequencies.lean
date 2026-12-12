module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.DualCubicFrequencies

variable {R : Type*} [CommRing R]

abbrev form (v a b c x y z : R) : R :=
  a*x^3+b*y^3+c*z^3-3*v*x*y*z

/-- Polynomial certificate eliminating the two slopes of a residue direction. -/
theorem eliminate (v a b c l k x y z : R) :
    form v a b c x y z =
    a*(x+l*y+k*z)*(x^2+(l*y)^2+(k*z)^2-x*(l*y)-x*(k*z)-(l*y)*(k*z))
    + (b-a*l^3)*y^3 + (c-a*k^3)*z^3 - 3*(v-a*l*k)*x*y*z := by ring

/-- Every frequency orthogonal to the direction makes the cubic vanish. -/
theorem annihilator (v a b c l k x y z : R)
    (hb : b = a*l^3) (hc : c = a*k^3) (hv : v = a*l*k)
    (ho : x+l*y+k*z = 0) : form v a b c x y z = 0 := by
  rw [eliminate v a b c l k, ho, hb, hc, hv]
  ring

/-- A difference of two frequencies for the same direction is a cubic zero. -/
theorem frequency_difference (v a b c l k x y z r s t : R)
    (hb : b = a*l^3) (hc : c = a*k^3) (hv : v = a*l*k)
    (h : x+l*y+k*z = 0) (g : r+l*s+k*t = 0) :
    form v a b c (x-r) (y-s) (z-t) = 0 := by
  apply annihilator v a b c l k _ _ _ hb hc hv
  rw [mul_sub, mul_sub, sub_add_sub_comm, sub_add_sub_comm, h, g, sub_self]

abbrev numerator (v a b c x y z : R) : R :=
  (x^3*b*c+y^3*a*c+z^3*a*b)^2 - 6*v^2*x*y*z*(x^3*b*c+y^3*a*c+z^3*a*b)
  - 4*(a*b*c-v^3)*(x^3*y^3*c+x^3*z^3*b+y^3*z^3*a)
  + 3*v*x^2*y^2*z^2*(4*a*b*c-v^3)

/-- On the shared-prime chart the x-axis with x nonzero is impossible.
This is the surviving first term of F when a and v vanish. -/
theorem shared_first_digit (x y z b c : R) :
    numerator 0 0 b c x y z = x^6*b^2*c^2 := by ring

/-- A line (0,1,k) on the shared-prime chart has the same cubic test. -/
theorem shared_line (b k x z : R) :
    form 0 0 b (b*k^3) x (-(k*z)) z = 0 := by ring

end Syxtek.CohenLenstra.DualCubicFrequencies

#print axioms Syxtek.CohenLenstra.DualCubicFrequencies.eliminate
#print axioms Syxtek.CohenLenstra.DualCubicFrequencies.annihilator
#print axioms Syxtek.CohenLenstra.DualCubicFrequencies.frequency_difference
#print axioms Syxtek.CohenLenstra.DualCubicFrequencies.shared_first_digit
#print axioms Syxtek.CohenLenstra.DualCubicFrequencies.shared_line
