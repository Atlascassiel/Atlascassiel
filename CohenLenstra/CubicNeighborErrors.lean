import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Error identities for the integer number of order-three lines in a field. -/

namespace Syxtek.CohenLenstra.CubicNeighborErrors

/-- The absolute error against one half encodes the trivial 3-Sylow event. -/
theorem absolute_line_error (m : ℕ) :
    |(m : ℝ) - 1/2| = (m : ℝ) - 1/2 + (if m = 0 then 1 else 0) := by
  cases m with
  | zero => norm_num
  | succ k =>
    have hk : 0 ≤ (k : ℝ) := by positivity
    simp only [Nat.cast_succ, Nat.succ_ne_zero, if_false, add_zero]
    exact abs_of_nonneg (by linarith)

/-- Replacing one half by a measured neighboring average has an explicit error
in the identity for ordered distinct lines. -/
theorem neighbor_pair_error (x y : ℝ) :
    (x-y)^2 - (x*(x-1) + 1/4) = (y-1/2) * ((y-1/2) - 2*(x-1/2)) := by
  ring

/-- A uniform error in the neighboring average needs only a first absolute
moment of x to control the change in the squared test. -/
theorem neighbor_pair_error_bound (x y ε : ℝ) (hy : |y-1/2| ≤ ε) :
    |(x-y)^2 - (x*(x-1) + 1/4)| ≤ ε * (ε + 2*|x-1/2|) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hy
  rw [neighbor_pair_error, abs_mul]
  calc
    _ ≤ |y-1/2| * (|y-1/2| + |2*(x-1/2)|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr

end Syxtek.CohenLenstra.CubicNeighborErrors
