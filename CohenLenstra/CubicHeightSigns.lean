import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.CubicHeightSigns

/-- Factor the polynomial with distinguished root x+y. -/
theorem sum_root_factor {R : Type*} [CommRing R] (t x y : R) :
    t^3-3*x*y*t-(x^3+y^3) =
      (t-(x+y))*(t^2+t*(x+y)+(x-y)^2+x*y) := by ring

/-- On the nonnegative axis the cubic comparison tests the sum of its two radicals. -/
theorem sum_root_cutoff (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ t^3-3*x*y*t-(x^3+y^3) ↔ x+y ≤ t := by
  rw [sum_root_factor]
  have hpos : 0 < t^2+t*(x+y)+(x-y)^2+x*y := by positivity
  rw [mul_nonneg_iff_of_pos_right hpos, sub_nonneg]

/-- A separate sign check preserves the correct branch when removing a square root. -/
theorem signed_square_cutoff (p v : ℝ) (hv : 0 ≤ v) :
    v ≤ p ↔ 0 ≤ p ∧ v^2 ≤ p^2 := by
  constructor
  · intro h
    exact ⟨hv.trans h, by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ p+v by linarith)]⟩
  · rintro ⟨hp,hs⟩
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v+p by linarith)]

end Syxtek.CohenLenstra.CubicHeightSigns
