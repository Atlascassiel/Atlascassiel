import Mathlib.Tactic

namespace Syxtek.CohenLenstra.SquarefreeUnitPlanes

/-- Completing the square for a prescribed trace. -/
theorem trace_square {R : Type*} [CommRing R] (k q t B : R)
    (h : k*q*B = k^2*t^2+(k^2-q^2)*t+k^2+q^2) :
    (2*k^2*t+k^2-q^2)^2-4*k^3*q*B = q^4-6*k^2*q^2-3*k^4 := by
  linear_combination -4*k^2*h

/-- The two right sides after separating the neighboring quadratic factors. -/
theorem neighboring_norms {R : Type*} [CommRing R] (q k : R) :
    (q^4-6*k^2*q^2-3*k^4+8*k^3*q = (q-k)^3*(q+3*k)) ∧
    (q^4-6*k^2*q^2-3*k^4-8*k^3*q = (q+k)^3*(q-3*k)) := by
  constructor <;> ring

/-- A shared trace at distinct primes gives a norm equation in a quadratic field. -/
theorem collision_norm {R : Type*} [CommRing R] (p q a b s c d : R)
    (ha : a^2-p*s = c) (hb : b^2-q*s = d) :
    (q*a)^2-p*q*b^2 = q*(q*c-p*d) := by
  linear_combination q^2*ha-p*q*hb

/-- Nonzero right side for two distinct positive primes larger than three times k. -/
theorem collision_constant {R : Type*} [CommRing R] (p q k : R) :
    q*(p^4-6*k^2*p^2-3*k^4)-p*(q^4-6*k^2*q^2-3*k^4) =
      (p-q)*(p*q*(p^2+p*q+q^2-6*k^2)+3*k^4) := by
  ring

/-- The two quartics at the fixed auxiliary prime seven. -/
theorem fixed_seven {R : Type*} [CommRing R] (t : R) :
    ((t^2-48*t+50)^2-4*7^2 = (t^2-48*t+36)*(t^2-48*t+64)) ∧
    ((9*t^2-40*t+58)^2-4*21^2 = (t-4)*(9*t-4)*(9*t^2-40*t+100)) := by
  constructor <;> ring

end Syxtek.CohenLenstra.SquarefreeUnitPlanes
