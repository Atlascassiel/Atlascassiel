import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Euler factors after averaging the raw conductor of an odd ideal power. -/

namespace Syxtek.CohenLenstra.OddConductorMass

/-- Here m is the prime power at the exceptional ramified conductor valuation. -/
theorem averaged_odd_mass (p m : ℚ) (hp : 1 < p) (hm : m ≠ 0) :
    (1 - 1/p) * (1 - 2/p^2 + 1/p^3) +
      ((1 - 1/p) * (1 - 1/p^2))/p +
      ((1 - 1/p)/m) * ((1 - 1/p)*m/p^2) = (1 - 1/p^2)^2 := by
  have hn : p ≠ 0 := by linarith
  field_simp [hn, hm]
  ring

/-- The ramified factor after averaging is the total factor divided by p+1. -/
theorem averaged_odd_ramified_mass (p : ℚ) (hp : 1 < p) :
    (1 - 1/p) * ((p-1)^2/p^3) +
      ((1 - 1/p) * (1 - 1/p^2))/(p*(p+1)) +
      (1 - 1/p)^2/p^2 = (1 - 1/p^2)^2/(p+1) := by
  have hn : p ≠ 0 := by linarith
  have hs : p+1 ≠ 0 := by linarith
  field_simp [hn, hs]
  ring

end Syxtek.CohenLenstra.OddConductorMass
