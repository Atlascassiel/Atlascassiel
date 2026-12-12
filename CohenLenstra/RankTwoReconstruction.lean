module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Syxtek.CohenLenstra.RankTwoReconstruction

variable {R : Type*} [CommRing R]

abbrev det (v a b c : R) : R := a*b*c - v^3

abbrev quad (v a x y z : R) : R := a*y*z - v*x^2

abbrev traceNum (v a b c x y z : R) : R :=
  v*(x^3*b*c + y^3*a*c + z^3*a*b) - x*y*z*(2*a*b*c+v^3)

abbrev discNum (v a b c x y z : R) : R :=
  (x^3*b*c+y^3*a*c+z^3*a*b)^2 - 6*v^2*x*y*z*(x^3*b*c+y^3*a*c+z^3*a*b)
  - 4*(a*b*c-v^3)*(x^3*y^3*c+x^3*z^3*b+y^3*z^3*a)
  + 3*v*x^2*y^2*z^2*(4*a*b*c-v^3)

/-- The signed discriminant numerator works before any divisibility assumptions. -/
theorem discriminant (v a b c x y z : R) :
    traceNum v a b c x y z ^ 2 -
      4*det v a b c*quad v a x y z*quad v b y z x*quad v c z x y =
      v^2*discNum v a b c x y z := by ring

/-- This identity certifies the norm relation for each of the three generators. -/
theorem norm_numerator (v a b c x y z : R) :
    x*a*traceNum v a b c x y z =
      v^2*(quad v a x y z)^2 - x^2*quad v a x y z*det v a b c
        - a^2*quad v b y z x*quad v c z x y := by ring

set_option maxHeartbeats 1200000 in
/-- The quadratic factor supplies the cubic product relation in the reverse direction. -/
theorem product_factorization (v a b c x y z T : R) :
    let m := det v a b c
    let A := quad v a x y z
    let B := quad v b y z x
    let C := quad v c z x y
    (a*m*T + A*x)*(b*m*T + B*y)*(c*m*T + C*z) - m^3*v^3*T^3 =
      (m*T + x*y*z)*(m^3*T^2 - m*traceNum v a b c x y z*T + A*B*C) := by ring

/-- Divide this identity by v² after the previous norm constraint is known. -/
theorem generator_norm (v a x u A B C : R)
    (h : x*a*u = v^2*A^2 - x^2*A - a^2*B*C) :
    (2*A*x + u*a)^2 - a^2*(u^2 - 4*A*B*C) = 4*v^2*A^3 := by
  linear_combination 4*A*h

end Syxtek.CohenLenstra.RankTwoReconstruction

#print axioms Syxtek.CohenLenstra.RankTwoReconstruction.discriminant
#print axioms Syxtek.CohenLenstra.RankTwoReconstruction.norm_numerator
#print axioms Syxtek.CohenLenstra.RankTwoReconstruction.product_factorization
#print axioms Syxtek.CohenLenstra.RankTwoReconstruction.generator_norm
