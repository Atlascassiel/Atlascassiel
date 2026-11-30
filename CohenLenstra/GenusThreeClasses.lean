import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Three independent cubic-residue tests for an imaginary quadratic family -/

namespace Syxtek.CohenLenstra.GenusThree

theorem tangent_norms (x : ℚ) :
    (146408080 + 741 * (x - 132496)) ^ 2 -
        (x ^ 3 + 151593 * x ^ 2 + 124140272256 * x) = -(x - 132496) ^ 3 ∧
    (2865180 + 149 * (x - 11236)) ^ 2 -
        (x ^ 3 - 11507 * x ^ 2 + 733665856 * x) = -(x - 11236) ^ 3 ∧
    (26857815296 - 10803 * (x - 121528576)) ^ 2 -
        (x ^ 3 - 247880919 * x ^ 2 + 15361355896233984 * x) =
          -(x - 121528576) ^ 3 := by
  constructor
  · ring
  constructor <;> ring

theorem three_residues (a b c : ZMod 3)
    (at43 : 2*a + 2*b + c = 0) (at61 : b + 2*c = 0)
    (at67 : 2*a + 2*b = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  revert a b c
  decide

theorem positive_octic (s : ℝ) :
    0 < 403052832*s^8 + 123864663*s^6 + 14286554*s^4 + 732927*s^2 + 14112 := by
  positivity

end Syxtek.CohenLenstra.GenusThree
