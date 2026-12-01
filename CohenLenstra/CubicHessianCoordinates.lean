import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial coordinates for inverse pairs of order-three classes. -/

namespace Syxtek.CohenLenstra.CubicHessianCoordinates

/-- The signed generator trace and raw conductor solve the cubic norm equation. -/
theorem cubic_hessian_norm (A B C E : ℤ) :
    (2 * (B^2 - A*C) * B - A * (B*C - A*E))^2 -
      ((B*C - A*E)^2 - 4 * (B^2 - A*C) * (C^2 - B*E)) * A^2 =
      4 * (B^2 - A*C)^3 := by
  ring

/-- Conditional on a fundamental discriminant, a prime is common to A and B
with local probability 1 / (p+1)^2. -/
theorem common_ramified_factor (p : ℚ) (hp : 1 < p) :
    ((1-1/p)/p)^2 = (1-1/p^2)^2 / (p+1)^2 := by
  have hn : p ≠ 0 := by linarith
  have hs : p+1 ≠ 0 := by linarith
  field_simp [hn, hs]
  ring

/-- Missing a rank threshold discards at least the difference in the two
line counts. The hypothesis bounds the number of retained lines. -/
theorem omitted_lines_at_threshold (all kept smaller larger : ℕ)
    (hkeep : kept ≤ smaller) (hall : larger ≤ all) :
    larger - smaller ≤ all - kept := by
  omega

/-- The number of new order-three lines on raising the rank by one. -/
theorem rank_line_jump (j : ℕ) :
    (3^(j+1)-1)/2 = (3^j-1)/2 + 3^j := by
  rw [pow_succ]
  have hp : 0 < (3 : ℕ)^j := Nat.pow_pos (by decide)
  omega

end Syxtek.CohenLenstra.CubicHessianCoordinates
