module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.OutsideSquares

variable {R : Type*} [CommRing R]

abbrev sextic (v a b c x y z : R) : R :=
  (x^3*b*c+y^3*a*c+z^3*a*b)^2 - 6*v^2*x*y*z*(x^3*b*c+y^3*a*c+z^3*a*b)
  - 4*(a*b*c-v^3)*(x^3*y^3*c+x^3*z^3*b+y^3*z^3*a)
  + 3*v*x^2*y^2*z^2*(4*a*b*c-v^3)

abbrev disc (A B C D : R) : R :=
  B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D

/-- Restrict the scaled cubic to the line xX + yY + zZ = 0. -/
theorem line_section (v a b c x y z X Y : R) :
    a*(z*X)^3+b*(z*Y)^3+c*(-x*X-y*Y)^3-3*v*(z*X)*(z*Y)*(-x*X-y*Y) =
    (a*z^3-c*x^3)*X^3+3*x*(v*z^2-c*x*y)*X^2*Y+
    3*y*(v*z^2-c*x*y)*X*Y^2+(b*z^3-c*y^3)*Y^3 := by ring

/-- The discriminant of that binary section is the sextic times -27 z^6. -/
theorem dual_discriminant (v a b c x y z : R) :
    disc (a*z^3-c*x^3) (3*x*(v*z^2-c*x*y))
      (3*y*(v*z^2-c*x*y)) (b*z^3-c*y^3) =
      -27*z^6*sextic v a b c x y z := by ring

/-- The lift condition is linear in the line multiplier and the next digits. -/
theorem factor_lift (p t f g : R) :
    t^6*(p*f)+p*t^5*g = p*t^5*(t*f+g) := by ring

/-- The multiplier may be changed by p*k. The linear condition is unchanged
provided the gradient pairs to zero with the residue direction. -/
theorem lift_representative (f t k g i j x y z a b c : R) :
    t*f + (x-k*a)*g + (y-k*b)*i + (z-k*c)*j =
    t*f + x*g + y*i + z*j - k*(a*g+b*i+c*j) := by ring

end Syxtek.CohenLenstra.OutsideSquares

#print axioms Syxtek.CohenLenstra.OutsideSquares.line_section
#print axioms Syxtek.CohenLenstra.OutsideSquares.dual_discriminant
#print axioms Syxtek.CohenLenstra.OutsideSquares.factor_lift
#print axioms Syxtek.CohenLenstra.OutsideSquares.lift_representative
