module

public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.RankTwoMass

variable {R : Type*} [CommRing R]

abbrev m (v a b c : R) : R := a*b*c - v^3

abbrev A (v a x y z : R) : R := a*y*z - v*x^2

abbrev S (a b c x y z : R) : R := x^3*b*c + y^3*a*c + z^3*a*b

abbrev U (v a b c x y z : R) : R :=
  v*S a b c x y z - x*y*z*(2*a*b*c+v^3)

abbrev W (v a b c x y z : R) : R :=
  a*(S a b c x y z-3*v^2*x*y*z) - 2*x^3*m v a b c

/-- The numerator of the first cube generator trace has no v denominator. -/
theorem cube_trace (v a b c x y z : R) :
    2*A v a x y z*x*m v a b c + a*U v a b c x y z = v*W v a b c x y z := by ring

def det3 (a b c d e f g h i : R) : R :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def det4 (a b c d e f g h i j k l p q r s : R) : R :=
  a*det3 f g h j k l q r s - b*det3 e g h i k l p r s +
  c*det3 e f h i j l p q s - d*det3 e f g i j k p q r

set_option maxHeartbeats 5000000 in
/-- Cleared Jacobian of (u,Y2,Y3,Y4) in (c,x,y,z), holding (v,a,b) fixed. -/
theorem jacobian (v a b c x y z : R) :
    det4
      (m v a b c*(v*(x^3*b+y^3*a)-2*x*y*z*a*b)-2*a*b*U v a b c x y z)
      (3*v*x^2*b*c-y*z*(2*a*b*c+v^3))
      (3*v*y^2*a*c-x*z*(2*a*b*c+v^3))
      (3*v*z^2*a*b-x*y*(2*a*b*c+v^3))
      (-(a*b*A v a x y z)) (-2*v*x) (a*z) (a*y)
      (-(a*b*A v b y z x)) (b*z) (-2*v*y) (b*x)
      (m v a b c*x*y-a*b*A v c z x y) (c*y) (c*x) (-2*v*z) =
    -(v^2*W v a b c x y z*W v b c a y z x) := by
  unfold det4 det3
  ring

end Syxtek.CohenLenstra.RankTwoMass

#print axioms Syxtek.CohenLenstra.RankTwoMass.cube_trace
#print axioms Syxtek.CohenLenstra.RankTwoMass.jacobian
