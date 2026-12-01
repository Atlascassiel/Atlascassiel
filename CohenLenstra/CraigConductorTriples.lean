import Mathlib.Tactic.Ring

/-! Craig's three monic norm equations and their binary slices. -/
namespace Syxtek.CohenLenstra.CraigConductorTriples

def disc (x y z : ℤ) := (x^3+y^3-z^3)^2 - 4*(x*y)^3

/-- The three products are norms of three ideal-cube generators in one field. -/
theorem craig_three_norms (x y z : ℤ) :
    (x^3+y^3-z^3)^2 - 4*(x*y)^3 = (x^3-y^3+z^3)^2 - 4*(x*z)^3 ∧
    (x^3+y^3-z^3)^2 - 4*(x*y)^3 = (-x^3+y^3+z^3)^2 - 4*(y*z)^3 := by
  constructor <;> ring

/-- Real coefficient in the product of the first two generators. -/
theorem three_generator_product (x y z : ℤ) :
    (x^3+y^3-z^3)*(x^3-y^3+z^3) + disc x y z =
      -2*x^3*(-x^3+y^3+z^3) := by
  unfold disc
  ring

/-- On a fixed slope the ternary sextic has only three binary coefficients. -/
theorem sliced_sextic (x w m n : ℤ) :
    disc x (n*w) (m*w) =
      x^6 - 2*(m^3+n^3)*x^3*w^3 + (m^3-n^3)^2*w^6 := by
  unfold disc
  ring

/-- The order-five norm equations use the same three traces. -/
theorem craig_five_norms (x y z : ℤ) :
    (x^5+y^5-z^5)^2 - 4*(x*y)^5 = (x^5-y^5+z^5)^2 - 4*(x*z)^5 ∧
    (x^5+y^5-z^5)^2 - 4*(x*y)^5 = (-x^5+y^5+z^5)^2 - 4*(y*z)^5 := by
  constructor <;> ring

/-- Square slopes split the degree-ten form into two binary quintics. -/
theorem square_slope_quintics (x w m n : ℤ) :
    (x^5+(n^2*w)^5-(m^2*w)^5)^2 - 4*(x*(n^2*w))^5 =
      (x^5-(m^5+n^5)^2*w^5)*(x^5-(m^5-n^5)^2*w^5) := by
  ring

end Syxtek.CohenLenstra.CraigConductorTriples
