import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.CommonInertNonics

/-- The action of a central translation followed by a reflection on nine points. -/
def reflected (z : ZMod 3) (v : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 :=
  (-v.1, v.2 + z)

def returnTime (z x : ZMod 3) : ℕ :=
  if z = 0 then (if x = 0 then 1 else 2) else (if x = 0 then 3 else 6)

theorem exact_return (z x y : ZMod 3) :
    (reflected z)^[returnTime z x] (x,y) = (x,y) ∧
      ∀ n : Fin 7, 0 < n.val → n.val < returnTime z x →
        (reflected z)^[n.val] (x,y) ≠ (x,y) := by
  revert z x y
  decide

/-- Contributions of a single field after averaging over its quadratic sign. -/
theorem plane_variance (n : ℚ) :
    (9 / 2) * ((2 / 9) * n + ((2 / 3) * n) ^ 2) - n ^ 2 = n + n ^ 2 := by
  ring

/-- There are four nonic fields per plane and 48 ordered quotient bases. -/
theorem nonic_normalization (m n : ℚ) :
    48 * (3 * m / 4 - n) = 36 * m - 48 * n := by ring

end Syxtek.CohenLenstra.CommonInertNonics
