module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.SmallNormal

variable {R : Type*} [CommRing R]

/-- Eliminate a,b from the three normal values and the modulus. -/
theorem normal_elimination (j t a b z x y w : R) :
    ((j*a*b-t*z^3)*x^2+(t*z*x^2-j*y*w)*z^2)*y*w +
    j*z*((z*y^2-a*x*w)*w^2+(z*w^2-b*x*y)*y^2) =
    j*(z*y^2-a*x*w)*(z*w^2-b*x*y) := by ring

/-- Combine the elimination equation with k*p = t*z*x^2-j*y*w.
The two error terms on the right vanish at the actual quotients. -/
theorem quotient_conic (j t z h p k l m x y w : R) :
    (h*k*x^2+k^2*z^2+j^2*l*m)*y*w + j*z*k*(l*w^2+m*y^2) -
      j*t*z*l*m*x^2 =
    k*((h*x^2+k*z^2)*y*w+j*z*(l*w^2+m*y^2)-j*p*l*m) +
      j*l*m*(k*p-t*z*x^2+j*y*w) := by ring

/-- Keep the divisibility by j when using the first quotient. -/
theorem quotient_divisor (j t a b z h k x y w : R) :
    t*z*(h*x^2+k*z^2) - j*(h*y*w+k*a*b) =
    h*(t*z*x^2-j*y*w)-k*(j*a*b-t*z^3) := by ring

/-- Integral norm form of a binary quadratic equation. -/
theorem quadratic_norm (A B C y w : R) :
    (2*A*y+B*w)^2-(B^2-4*A*C)*w^2 =
    4*A*(A*y^2+B*y*w+C*w^2) := by ring

/-- A zero discriminant with the signed root r of l*m forces -h*k
to be a rational square when x is nonzero. -/
theorem zero_discriminant (j z h k l m x r : R) :
    h*k*x^2+(k*z-j*r)^2 =
    (h*k*x^2+k^2*z^2+j^2*l*m-2*j*z*k*r)+j^2*(r^2-l*m) := by ring

end Syxtek.CohenLenstra.SmallNormal

#print axioms Syxtek.CohenLenstra.SmallNormal.normal_elimination
#print axioms Syxtek.CohenLenstra.SmallNormal.quotient_conic
#print axioms Syxtek.CohenLenstra.SmallNormal.quotient_divisor
#print axioms Syxtek.CohenLenstra.SmallNormal.quadratic_norm
#print axioms Syxtek.CohenLenstra.SmallNormal.zero_discriminant
