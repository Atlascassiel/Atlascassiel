module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Basic

public section

namespace Syxtek.CohenLenstra.ConductorRays

/-- At a split prime remove equal exponents and leave a multiple of three
    on just one side. The residual ideal has norm a cube. -/
theorem split_residual (a b r : ℕ) (hab : a ≤ b) (hr : a+b = 3*r) :
    ∃ k j : ℕ, 3*k = 2*a + (b-a)%3 ∧ b = a + (b-a)%3 + 3*j ∧
      r = k+j ∧ 2*a ≤ 3*k ∧ 3*k ≤ 2*a+2 := by
  refine ⟨r - (b-a)/3, (b-a)/3, ?_⟩
  omega

/-- s is the conductor exponent, c the rational content and k the
    norm exponent removed before counting primitive rays. -/
theorem local_loss (s c k : ℕ) (h : 2*c ≤ 3*k) :
    s ≤ k + (s-c) + s/3 := by
  omega

/-- A perfect cube is the first place a whole unit of loss is possible. -/
theorem three_rows (s a b c i j k : ℕ)
    (hi : 2*a ≤ 3*i) (hj : 2*b ≤ 3*j) (hk : 2*c ≤ 3*k) :
    3*s ≤ i+j+k + (s-a)+(s-b)+(s-c) + 3*(s/3) := by
  have h₁ := local_loss s a i hi
  have h₂ := local_loss s b j hj
  have h₃ := local_loss s c k hk
  omega

variable {R : Type*} [CommRing R]

/-- Imaginary coefficient of a cube in the quadratic algebra. -/
theorem cube_slope (x y d : R) :
    (x*x+d*y*y)*y + (x*y+y*x)*x = y*(3*x^2+d*y^2) := by
  ring

/-- A unit imaginary coordinate changes the equation to a quadratic. -/
theorem slope_chart (x y d t : R) (hy : IsUnit y) (hx : x = t*y)
    (hc : y*(3*x^2+d*y^2) = 0) : 3*t^2+d = 0 := by
  apply (hy.pow 3).mul_right_inj.mp
  rw [mul_zero]
  rw [hx] at hc
  linear_combination hc

/-- Two solutions in one simple residue class agree at the full modulus. -/
theorem slope_unique (d t u : R) (ht : 3*t^2+d = 0) (hu : 3*u^2+d = 0)
    (h : IsUnit (3*(t+u))) : t = u := by
  apply h.mul_left_inj.mp
  linear_combination ht - hu

/-- Proportional residues force the lattice determinant to vanish. -/
theorem ray_determinant (a b c d t : R) (hc : c = t*a) (hd : d = t*b) :
    a*d-b*c = 0 := by
  rw [hc, hd]
  ring

/-- When p divides v and one coefficient, the next two digits of the
    discriminant numerator reduce to one square. -/
theorem shared_lift (p V P J K U H n : R) :
    (p*P+p^3*J)^2 - 6*(p*V)^2*(p*n)*(p*P+p^3*J)
      - 4*(p*K-p^3*V^3)*(p*U+p^3*H) + 3*p*V*(p*n)^2*(4*p*K-(p*V)^3)
      - p^2*(P^2-4*K*U) =
    p^4*(2*P*J+p^2*J^2-6*V^2*n*(P+p^2*J)
      -4*K*H+4*V^3*(U+p^2*H)+3*V*n^2*(4*K-p^2*V^3)) := by
  ring

theorem shared_square (A b c y z : R) :
    (A*(c*y^3+b*z^3))^2-4*(A*b*c)*(A*y^3*z^3) = A^2*(c*y^3-b*z^3)^2 := by
  ring

end Syxtek.CohenLenstra.ConductorRays

#print axioms Syxtek.CohenLenstra.ConductorRays.split_residual
#print axioms Syxtek.CohenLenstra.ConductorRays.local_loss
#print axioms Syxtek.CohenLenstra.ConductorRays.three_rows
#print axioms Syxtek.CohenLenstra.ConductorRays.cube_slope
#print axioms Syxtek.CohenLenstra.ConductorRays.slope_chart
#print axioms Syxtek.CohenLenstra.ConductorRays.slope_unique
#print axioms Syxtek.CohenLenstra.ConductorRays.ray_determinant
#print axioms Syxtek.CohenLenstra.ConductorRays.shared_lift
#print axioms Syxtek.CohenLenstra.ConductorRays.shared_square
