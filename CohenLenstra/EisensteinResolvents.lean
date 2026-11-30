import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact signs and norms for the cubic resolvent used in the class symbol. -/

namespace Syxtek.CohenLenstra

theorem eisenstein_cube_coordinates {R : Type*} [CommRing R] (w a b : R)
    (hw : w^2 + w + 1 = 0) :
    (a+b*w)^3 = a^3 - 3*a*b^2 + b^3 + (3*a^2*b - 3*a*b^2)*w := by
  linear_combination (b^3*w + 3*a*b^2 - b^3) * hw

/-- The rotation taking x to y multiplies this resolvent by w. -/
theorem eisenstein_resolvent_rotation {R : Type*} [CommRing R] (w x y z : R)
    (hw : w^2 + w + 1 = 0) :
    (y-z)+(x-z)*w = w*((x-y)+(z-y)*w) := by
  linear_combination (y-z) * hw

theorem eisenstein_oriented_resolvent_cube {R : Type*} [CommRing R] (w x y z : R)
    (hw : w^2 + w + 1 = 0) :
    2*((x-y)+(z-y)*w)^3 =
      2*(x+y+z)^3 - 9*(x+y+z)*(x*y+x*z+y*z) + 27*x*y*z +
        3*(1+2*w)*(y-x)*(z-x)*(z-y) := by
  rw [eisenstein_cube_coordinates _ _ _ hw]
  ring

theorem eisenstein_resolvent_discriminant {R : Type*} [CommRing R] (s t n : R) :
    (2*s^3-9*s*t+27*n)^2 +
        27*(s^2*t^2 - 4*t^3 - 4*s^3*n - 27*n^2 + 18*s*t*n) =
      4*(s^2-3*t)^3 := by ring

/-- Four times the norm of the Jacobi-symbol numerator. -/
theorem eisenstein_class_symbol_norm {R : Type*} [CommRing R] (v i b u a c D : R)
    (hd : v^2-27*D*i^2 = 4*u^3) (hq : b^2+D = 4*a*c) :
    v^2+27*i^2*b^2 = 4*(u^3+27*i^2*a*c) := by
  linear_combination hd + 27*i^2*hq

end Syxtek.CohenLenstra
