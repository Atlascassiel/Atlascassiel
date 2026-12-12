module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.FrequencyNorm

variable {R : Type*} [CommRing R]

abbrev form (j t a b z v x y : R) : R :=
  j*v^3+t*a*x^3+t*b*y^3-3*t*v*x*y*z

/-- An integral certificate for replacing the cubic by a split product.
Use A^3 = j^2*t*a, a*B^3 = j*t^2*z^3 and A*B = j*t*z. -/
theorem norm_certificate (j t a b z v x y A B : R) :
    a*((j*v)^3+(A*x)^3+(B*y)^3-3*j*v*(A*x)*(B*y)) =
    a*j^2*form j t a b z v x y-j*t*(j*a*b-t*z^3)*y^3 +
    a*x^3*(A^3-j^2*t*a)+y^3*(a*B^3-j*t^2*z^3)-3*a*j*v*x*y*(A*B-j*t*z) := by ring

/-- For a primitive cube root r the last term vanishes. -/
theorem split_certificate (r X Y Z : R) :
    (X+Y+Z)*(X+r*Y-(1+r)*Z)*(X-(1+r)*Y+r*Z) =
    X^3+Y^3+Z^3-3*X*Y*Z-(X+Y+Z)*(r^2+r+1)*(Y-Z)^2 := by ring

/-- The determinant of the three rows, squared to retain its exact loss at 3. -/
theorem determinant_square (r j A B : R) :
    (j*((r*A)*(r*B)-(-(1+r)*B)*(-(1+r)*A))
     - A*(j*(r*B)-(-(1+r)*B)*j)
     + B*(j*(-(1+r)*A)-(r*A)*j))^2 =
    9*(j*A*B)^2*(4*(r^2+r+1)-3) := by ring

/-- Recover the missing coefficient c from a solution of the original equation. -/
theorem recover (j t a b c v x y z : R) :
    (j*a*b-t*z^3)*c-form j t a b z v x y =
      j*(a*b*c-v^3)-t*(a*x^3+b*y^3+c*z^3-3*v*x*y*z) := by ring

/-- Eliminate the last coordinate of a pair of lattice vectors. Swapping
the last two coordinates supplies the second normal relation. -/
theorem normal_value (j t a b z v x y V X Y : R) :
    form j t a b z (Y*v-y*V) (Y*x-y*X) (Y*y-y*Y) =
    -j*(y*V-Y*v)^3+t*a*(x*Y-X*y)^3 := by ring

end Syxtek.CohenLenstra.FrequencyNorm

#print axioms Syxtek.CohenLenstra.FrequencyNorm.norm_certificate
#print axioms Syxtek.CohenLenstra.FrequencyNorm.split_certificate
#print axioms Syxtek.CohenLenstra.FrequencyNorm.determinant_square
#print axioms Syxtek.CohenLenstra.FrequencyNorm.recover
#print axioms Syxtek.CohenLenstra.FrequencyNorm.normal_value
