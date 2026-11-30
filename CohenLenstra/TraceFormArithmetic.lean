import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Polynomial identities for evaluating the two orientations of cubic Frobenius. -/

namespace Syxtek.CohenLenstra

/-- The cyclic sums distinguish the two orientations even in characteristic two
when the roots are distinct. No division by two occurs in this identity. -/
theorem cubic_orientation_difference {R : Type*} [CommRing R] (x y z : R) :
    (x^2*y + y^2*z + z^2*x) - (x^2*z + y^2*x + z^2*y) =
      -(y-x)*(z-x)*(z-y) := by
  ring

/-- The sum uses only elementary symmetric functions of the three roots. -/
theorem cubic_orientation_sum {R : Type*} [CommRing R] (x y z : R) :
    (x^2*y + y^2*z + z^2*x) + (x^2*z + y^2*x + z^2*y) =
      (x+y+z)*(x*y+x*z+y*z)-3*x*y*z := by
  ring

theorem cubic_orientation_separates {K : Type*} [Field K] {x y z : K}
    (hxy : y ≠ x) (hxz : z ≠ x) (hyz : z ≠ y) :
    x^2*y + y^2*z + z^2*x ≠ x^2*z + y^2*x + z^2*y := by
  apply sub_ne_zero.mp
  rw [cubic_orientation_difference]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hxy))
    (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)

/-- Squaring a trace-form class removes a possible ramified prime class of
order two and recovers a generator of the same order-three line. -/
theorem trace_class_square_removes_twist {A : Type*} [CommGroup A] (t y : A)
    (ht : t^2 = 1) (hy : y^3 = 1) : (t*y)^2 = y⁻¹ := by
  rw [mul_pow, ht, one_mul]
  have h : y^2*y = 1 := by simpa only [← pow_succ] using hy
  calc
    y^2 = (y^2*y)*y⁻¹ := by simp [mul_assoc]
    _ = y⁻¹ := by rw [h, one_mul]

/-- The Hessian covariant controls the size of a real binary cubic in every
direction. For positive discriminant on the right this is a pointwise bound. -/
theorem hessian_controls_binary_cubic {R : Type*} [CommRing R] (a b c d u v : R) :
    let A := b^2-a*c
    let B := b*c-a*d
    let C := c^2-b*d
    let H := A*u^2+B*u*v+C*v^2
    let f := a*u^3+3*b*u^2*v+3*c*u*v^2+d*v^3
    let J := (a*u^2+2*b*u*v+c*v^2)*(B*u+2*C*v) -
      (b*u^2+2*c*u*v+d*v^2)*(2*A*u+B*v)
    4*H^3-J^2 = (4*A*C-B^2)*f^2 := by
  dsimp only
  ring

end Syxtek.CohenLenstra
