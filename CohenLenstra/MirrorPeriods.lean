import Mathlib

namespace Syxtek.CohenLenstra.MirrorPeriods

theorem reflected_count (negative real wild torsion realTorsion fixed : ℕ)
    (h₁ : torsion = 1 + 2 * negative) (h₂ : realTorsion = 1 + 2 * real)
    (h₃ : negative + wild = 3 * real + 1)
    (h₄ : fixed = torsion + 2 * wild) : fixed = 3 * realTorsion := by
  omega

def smallDigit (s a r : ℕ) : ℕ :=
  (s + (54 - r)) / (2 * a) + (s + (54 + r)) / (2 * a)

def sixDigits (s : ℕ) : ℕ :=
  smallDigit s 1 1 + smallDigit s 9 3 + smallDigit s 9 15 +
  smallDigit s 27 9 + smallDigit s 27 27 + smallDigit s 27 45

theorem digit_shift (s : ℕ) : sixDigits (s + 54) = sixDigits s + 72 := by
  simp only [sixDigits, smallDigit]
  omega

set_option maxRecDepth 8192 in
theorem nine_residue_counts :
    (List.range 9).map (fun r =>
      ((List.range 54).filter (fun s => sixDigits s % 9 == r)).length) =
      List.replicate 9 6 := by
  decide

theorem split_order_nine (h : ℕ) :
    (9 ∣ h ∧ ¬ 27 ∣ h) ↔ (6 * h % 81 = 27 ∨ 6 * h % 81 = 54) := by
  omega

theorem cubic_quadratic_discriminant (a b c : ℝ) :
    (4 * b ^ 3 - 18 * a * b * c) ^ 2 -
      4 * (27 * a ^ 2) * (4 * a * c ^ 3 - b ^ 2 * c ^ 2) =
      16 * (b ^ 2 - 3 * a * c) ^ 3 := by ring

theorem roots_jacobian (r x y : ℝ) :
    -((2*r + 2*x)*(-2*r*y) - 2*y*(-2*r*x)) +
      2*(2*x*(-2*r*y) - 2*y*(-(x^2 + y^2))) =
      4*y*((r-x)^2 + y^2) := by ring

end Syxtek.CohenLenstra.MirrorPeriods
