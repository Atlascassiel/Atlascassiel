import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local mass identities for the raw conductor of a cubic ideal generator. -/

namespace Syxtek.CohenLenstra.CubicConductorMass

/-- Averaging the conductor weight at one prime gives its squared zeta factor. -/
theorem averaged_mass (p : ℚ) (hp : 1 < p) :
    (1 - 2 / p^2 + 1 / p^3) *
      (1 + ((p^2 - 1) / (p^2 + p - 1) - 1) / p^2) = (1 - 1 / p^2)^2 := by
  have hn : p ≠ 0 := by linarith
  have hd : p^2 + p - 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg p])
  generalize he : p^2 + p - 1 = d at hd ⊢
  field_simp [hn, hd]
  rw [← he]
  ring

/-- Conductor valuations zero and one cancel their opposite ramification biases. -/
theorem averaged_ramification (p : ℚ) (hp : 1 < p) :
    (p - 1) / (p^2 + p - 1) + (2*p - 1) / (p^2 + p - 1) / p =
      (1 + 1/p) / (p + 1) := by
  have hn : p ≠ 0 := by linarith
  have hd : p^2 + p - 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg p])
  have hs : p + 1 ≠ 0 := by linarith
  generalize he : p^2 + p - 1 = d at hd ⊢
  field_simp [hn, hd, hs]
  rw [← he]
  ring

end Syxtek.CohenLenstra.CubicConductorMass
