import Mathlib.Tactic

/-! # Cubic equations for reflected virtual units -/

namespace Syxtek.CohenLenstra

/-- A rational norm cube gives the reflected cubic and its discriminant.
Here the two cubic radicals have product c, and a + b √f has norm c³. -/
theorem mirror_cubic_trace_discriminant {R : Type*} [CommRing R]
    (a b c f u v : R) (hprod : u * v = c) (htrace : u ^ 3 + v ^ 3 = 2 * a)
    (hnorm : a ^ 2 - f * b ^ 2 = c ^ 3) :
    (u + v) ^ 3 - 3 * c * (u + v) - 2 * a = 0 ∧
    -4 * (-3 * c) ^ 3 - 27 * (-2 * a) ^ 2 = -108 * f * b ^ 2 := by
  constructor
  · rw [← hprod, ← htrace]
    ring
  · linear_combination -108 * hnorm

/-- The norm in a quadratic extension tests whether a base element was a cube. -/
theorem cube_of_square_cube {G : Type*} [CommGroup G] {x : G}
    (h : ∃ a : G, x ^ 2 = a ^ 3) : ∃ b : G, x = b ^ 3 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨x / a, ?_⟩
  rw [div_pow, ← ha, show x ^ 3 = x * x ^ 2 from pow_succ' x 2]
  simp

end Syxtek.CohenLenstra
