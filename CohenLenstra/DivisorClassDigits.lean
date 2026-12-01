import Mathlib

namespace Syxtek.CohenLenstra.DivisorClassDigits

theorem cubic_unit_sign :
    ∀ x : ZMod 27, (4 * (1 + 3 * x)^3 - 3 * (1 + 3 * x) = 1) ∧
      (4 * (-1 + 3 * x)^3 - 3 * (-1 + 3 * x) = -1) := by decide

theorem six_step_sign_difference (u v : ℤ) :
    let next : ℤ × ℤ → ℤ × ℤ := fun t => (t.2, -3 * t.2 - 3 * t.1)
    next (next (next (next (next (next (u, v)))))) = (-27 * u, -27 * v) := by
  apply Prod.ext <;> dsimp <;> ring

theorem one_zero_coordinate :
    ∀ x y : ZMod 3, x^2 + y^2 = 1 →
      (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) := by decide

theorem ordinary_divisor_sum (s a b t : ℤ) (h : 27 ∣ s - (4 * b - 3 * a + 9 * t))
    (ha : 3 ∣ a - s) (ht : 3 ∣ 2 * t - s) : 27 ∣ s - 4 * (b - 3 * a) := by omega

theorem ninth_digit (s a b : ℤ) (hs : 9 ∣ s) (h : 27 ∣ s - 4 * (b - 3 * a)) :
    27 ∣ s - (b - 3 * a) := by omega

theorem single_cube_sum (s a b : ℤ) (ha : 9 ∣ a) (h : 27 ∣ s - (b - 3 * a)) :
    27 ∣ s - b := by omega

end Syxtek.CohenLenstra.DivisorClassDigits
