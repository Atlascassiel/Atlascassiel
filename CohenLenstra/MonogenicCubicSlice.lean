import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identities for descent of the Davis–Spearman–Yoo cubic triples. -/

namespace Syxtek.CohenLenstra.MonogenicCubicSlice

theorem cubic_product_is_cube {R : Type*} [CommRing R] (k e z : R)
    (hz : z^2 - (3*k^2+e^2)*z + 3*k^4 = 0) :
    (z-3*k*e)*z*(z+3*k*e) = (z-3*k^2)^3 := by
  linear_combination (9*k^2) * hz

theorem slice_hessian (k e : ℤ) :
    (e-k)^2-e*(e-k) = k*(k-e) ∧
    (e-k)^2-e*(2*e) = k^2-2*k*e-e^2 ∧
    (e-k)^2-(e-k)*(2*e) = k^2-e^2 := by
  exact ⟨by ring, by ring, by ring⟩

theorem slice_discriminant (k e : ℤ) :
    (k^2-2*k*e-e^2)^2 - 4*(k*(k-e))*(k^2-e^2) =
      -(3*k^4-6*k^2*e^2-e^4) := by
  ring

theorem least_cube_generator (k e : ℤ) :
    (2*k^3-3*k^2*e-e^3)^2 + (3*k^4-6*k^2*e^2-e^4)*e^2 =
      4*(k*(k-e))^3 := by
  ring

end Syxtek.CohenLenstra.MonogenicCubicSlice
