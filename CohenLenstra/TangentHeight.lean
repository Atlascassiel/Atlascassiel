module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.TangentHeight

variable {R : Type*} [CommRing R]

/-- The quadratic form in the last two partials divided by three. -/
abbrev quad (v b c x y z s t : R) : R :=
  b*c*(y*s+z*t)^2-2*v*x*(c*z*s^2+b*y*t^2)-3*v^2*x^2*s*t

/-- A homogeneous identity, even away from the cubic. -/
theorem quad_evaluation (v b c x y z : R) :
    let u := 3*v*x*y*z-b*y^3-c*z^3
    u*(u*b*c-v^3*x^3) =
      quad v b c x y z (b*y^2-v*x*z) (c*z^2-v*x*y) := by ring

/-- If the two partials divided by three are multiples of g, then g^2 divides
the coefficient times the determinant times the sixth power of the first coordinate. -/
theorem tangent_square (v a b c x y z g s t : R)
    (h : a*x^3 = 3*v*x*y*z-b*y^3-c*z^3)
    (hs : b*y^2-v*x*z = g*s) (ht : c*z^2-v*x*y = g*t) :
    g^2 ∣ a*(a*b*c-v^3)*x^6 := by
  refine ⟨quad v b c x y z s t, ?_⟩
  have eq : (3*v*x*y*z-b*y^3-c*z^3)*((3*v*x*y*z-b*y^3-c*z^3)*b*c-v^3*x^3) =
      quad v b c x y z (b*y^2-v*x*z) (c*z^2-v*x*y) := quad_evaluation v b c x y z
  rw [← h, hs, ht] at eq
  calc
    _ = a*x^3*(a*x^3*b*c-v^3*x^3) := by ring
    _ = quad v b c x y z (g*s) (g*t) := eq
    _ = _ := by ring

/-- Eliminate the three sixth powers with a Bezout certificate of primitivity. -/
theorem remove_coordinates (a b c m x y z g s t u : R)
    (hx : g^2 ∣ a*m*x^6) (hy : g^2 ∣ b*m*y^6) (hz : g^2 ∣ c*m*z^6)
    (h : s*x^6+t*y^6+u*z^6 = 1) : g^2 ∣ a*b*c*m := by
  rw [← mul_one (a*b*c*m), ← h,
    show a*b*c*m*(s*x^6+t*y^6+u*z^6) =
      a*m*x^6*(b*c*s)+b*m*y^6*(a*c*t)+c*m*z^6*(a*b*u) by ring]
  have join : ∀ {d e : R}, g^2 ∣ d → g^2 ∣ e → g^2 ∣ d + e :=
    fun ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i+j, (congrArg₂ (· + ·) hi hj).trans (mul_add _ _ _).symm⟩
  exact join (join (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _))
    (dvd_mul_of_dvd_left hz _)

end Syxtek.CohenLenstra.TangentHeight

#print axioms Syxtek.CohenLenstra.TangentHeight.quad_evaluation
#print axioms Syxtek.CohenLenstra.TangentHeight.tangent_square
#print axioms Syxtek.CohenLenstra.TangentHeight.remove_coordinates
