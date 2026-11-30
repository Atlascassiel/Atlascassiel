import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

/-! # Recovering a quadratic cube from a rational root of its cubic resolvent -/

namespace Syxtek.CohenLenstra

theorem mirror_trace_factor {R : Type*} [CommRing R] (t m : R) :
    (t^3 - 3*m*t)^2 - 4*m^3 = (t^2-m)^2 * (t^2-4*m) := by
  ring

/-- An explicit cube root in the original field. The quadratic discriminant
condition excludes the repeated-root case in which the denominator vanishes. -/
theorem cube_of_mirror_trace_root {K : Type*} [Field K] {z h m t : K}
    (hz : z^2-h*z+m^3 = 0) (ht : t^3-3*m*t = h) (separable : h^2 ≠ 4*m^3) :
    ((z+t*m)/(t^2-m))^3 = z := by
  have hn : t^2-m ≠ 0 := by
    intro he
    apply separable
    apply sub_eq_zero.mp
    rw [← ht, mirror_trace_factor, he, zero_pow (by decide), zero_mul]
  have H : (z+t*m)^3 - z*(t^2-m)^3 = 0 := by
    calc
      _ = (z+t^3)*(z^2-h*z+m^3) := by rw [← ht]; ring
      _ = 0 := by rw [hz, mul_zero]
  rw [div_pow]
  exact (div_eq_iff (pow_ne_zero _ hn)).mpr (sub_eq_zero.mp H)

/-- The discriminant of the depressed cubic with coefficient -3*n^m, when
its trace and conductor satisfy the imaginary quadratic norm equation. -/
theorem mirror_power_index_discriminant {R : Type*} [CommRing R]
    (c h D v : R) (hnorm : 4*c^3-h^2 = D*v^2) :
    -4*(-3*c)^3-27*(-h)^2 = 27*D*v^2 := by
  calc
    _ = 27*(4*c^3-h^2) := by ring
    _ = _ := by rw [hnorm]; ring

end Syxtek.CohenLenstra
