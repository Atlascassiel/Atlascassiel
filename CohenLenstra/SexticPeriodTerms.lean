import Mathlib

namespace Syxtek.CohenLenstra.SexticPeriodTerms

noncomputable def pairDigit (z y : ℝ) : ℤ := ⌊z + y⌋ + ⌊z - y⌋

theorem pair_bounds (z y : ℝ) :
    ⌊2 * z⌋ - 1 ≤ pairDigit z y ∧ pairDigit z y ≤ ⌊2 * z⌋ := by
  simpa only [pairDigit, show z + y + (z - y) = 2 * z by ring] using
    And.intro (Int.le_floor_add_floor (z + y) (z - y)) (Int.le_floor_add (z + y) (z - y))

theorem pair_shift (z y : ℝ) : pairDigit (z + 1) y = pairDigit z y + 2 := by
  simpa only [pairDigit, show z + 1 + y = (z + y) + 1 by ring,
    show z + 1 - y = (z - y) + 1 by ring, Int.floor_add_one] using
    (show (⌊z + y⌋ + 1) + (⌊z - y⌋ + 1) = (⌊z + y⌋ + ⌊z - y⌋) + 2 by ring)

theorem signed_middle_shift (c : ℤ) (z x y : ℝ) :
    2*c*(pairDigit (z+1) x + pairDigit (z+1) y) -
      2*c*(pairDigit z x + pairDigit z y) = 8*c := by
  simpa only [pair_shift] using
    (show 2*c*((pairDigit z x + 2) + (pairDigit z y + 2)) -
      2*c*(pairDigit z x + pairDigit z y) = 8*c by ring)

def sextic (s v : ℤ) : ℤ := s^6 - 56*s^3*v^3 + 676*v^6

theorem minus_mark (s v : ℤ) : (s^3 - 26*v^3)^2 - sextic s v = 4*(s*v)^3 := by
  unfold sextic
  ring

theorem plus_mark (s v : ℤ) : (s^3 + 26*v^3)^2 - sextic s v = 4*(3*s*v)^3 := by
  unfold sextic
  ring

theorem ramified_order_nine (h : ℕ) :
    (9 ∣ h ∧ ¬ 27 ∣ h) ↔ 8*h % 27 = 9 ∨ 8*h % 27 = 18 := by
  omega

end Syxtek.CohenLenstra.SexticPeriodTerms
