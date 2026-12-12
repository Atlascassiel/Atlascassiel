module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.FrequencyRank

variable {R : Type*} [CommRing R]

abbrev cubic (v a b c x y z : R) : R :=
  a*x^3+b*y^3+c*z^3-3*v*x*y*z

abbrev mixed (v a b c x y z X Y Z : R) : R :=
  3*(a*x^2*X+b*y^2*Y+c*z^2*Z-v*(X*y*z+x*Y*z+x*y*Z))

/-- The four coefficients of the binary cubic satisfy an extra linear relation.
For fixed nonzero coefficients the relation cuts out a proper hypersurface
in the six entries of the two frequencies. -/
theorem polar_relation (v a b c x y z X Y Z : R) :
    3*cubic v a b c x y z*X*Y*Z
    - mixed v a b c x y z X Y Z*(x*Y*Z+X*y*Z+X*Y*z)
    + mixed v a b c X Y Z x y z*(X*y*z+x*Y*z+x*y*Z)
    - 3*cubic v a b c X Y Z*x*y*z = 0 := by ring

/-- Restriction to two frequencies, without any division by 2 or 3. -/
theorem restrict_cubic (v a b c x y z X Y Z S T : R) :
    cubic v a b c (x*S+X*T) (y*S+Y*T) (z*S+Z*T) =
    cubic v a b c x y z*S^3 + mixed v a b c x y z X Y Z*S^2*T +
    mixed v a b c X Y Z x y z*S*T^2 + cubic v a b c X Y Z*T^3 := by ring

/-- Factorization for a single nonzero cubic multiple. The last summand
vanishes when t times the cubic equals j times the determinant. -/
theorem divisor_identity (v a b c x y z j t : R) :
    (j*a*b-t*z^3)*(j*a*c-t*y^3) =
    j^2*a*v^3+j*a^2*t*x^3-3*j*a*t*v*x*y*z+t^2*y^3*z^3 +
    j*a*(j*(a*b*c-v^3)-t*cubic v a b c x y z) := by ring

/-- Three independent coefficient columns if the two-by-two minors and
the first row entries are nonzero over the rationals. -/
theorem cube_minor (x y z X Y Z : R) :
    x^3*(3*y^2*Y*(3*z*Z^2)-3*z^2*Z*(3*y*Y^2))
    - y^3*(3*x^2*X*(3*z*Z^2)-3*z^2*Z*(3*x*X^2))
    + z^3*(3*x^2*X*(3*y*Y^2)-3*y^2*Y*(3*x*X^2)) =
    9*x*y*z*(x*Y-X*y)*(x*Z-X*z)*(y*Z-Y*z) := by ring

end Syxtek.CohenLenstra.FrequencyRank

#print axioms Syxtek.CohenLenstra.FrequencyRank.polar_relation
#print axioms Syxtek.CohenLenstra.FrequencyRank.restrict_cubic
#print axioms Syxtek.CohenLenstra.FrequencyRank.divisor_identity
#print axioms Syxtek.CohenLenstra.FrequencyRank.cube_minor
