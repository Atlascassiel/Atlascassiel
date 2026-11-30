import Mathlib.Tactic.Ring

/-! Integer identities used to lift and reduce an odd power of a quadratic ideal. -/

namespace Syxtek.CohenLenstra.OddPowerRootLift

def normPolynomial (e c x : ℤ) : ℤ := x ^ 2 + e * x + c

/-- One Newton correction doubles a root's divisibility, for composite moduli too. -/
theorem double_root {e c x m v : ℤ} (root : m ∣ normPolynomial e c x)
    (inverse : m ∣ 1 - (2 * x + e) * v) :
    m ^ 2 ∣ normPolynomial e c (x - normPolynomial e c x * v) := by
  obtain ⟨q, hq⟩ := root
  obtain ⟨w, hw⟩ := inverse
  refine ⟨q*w + q^2*v^2, ?_⟩
  calc
    _ = normPolynomial e c x * (1 - (2*x+e)*v) + (normPolynomial e c x)^2*v^2 := by
      unfold normPolynomial
      ring
    _ = _ := by rw [hq, hw]; ring

/-- The two elementary changes of basis used in positive-form reduction preserve the discriminant. -/
theorem reduction_discriminants (a b c t : ℤ) :
    (b + 2*a*t)^2 - 4*a*(c+b*t+a*t^2) = b^2-4*a*c ∧
    (-b)^2 - 4*c*a = b^2-4*a*c := by
  constructor <;> ring

end Syxtek.CohenLenstra.OddPowerRootLift
