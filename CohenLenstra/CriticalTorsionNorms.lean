import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer inequalities and the ramified valuation step in the short-ideal count. -/

namespace Syxtek.CohenLenstra.CriticalTorsionNorms

/-- On the critical interval the imaginary coordinate of the generator is one. -/
theorem critical_coordinate {X D M x y : ℤ}
    (hX : 0 < X) (hD : X < D) (hM : M ≤ X) (hy : 0 < y)
    (norm : x ^ 2 + D * y ^ 2 = 4 * M) : y = 1 := by
  by_contra h
  have htwo : 2 ≤ y := by omega
  have hsq : (2 : ℤ) ^ 2 ≤ y ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (show 0 ≤ y + 2 by omega)]
  have hprod := mul_le_mul_of_nonneg_left hsq (show 0 ≤ D by omega)
  nlinarith [sq_nonneg x]

/-- The product of the two generator coordinates is bounded by the norm product. -/
theorem pair_coordinate_bound {D M N x u y z : ℤ} (hD : 0 ≤ D)
    (first : x ^ 2 + D * y ^ 2 = 4 * M)
    (second : u ^ 2 + D * z ^ 2 = 4 * N) :
    D ^ 2 * (y * z) ^ 2 ≤ 16 * (M * N) := by
  have h₁ : D * y ^ 2 ≤ 4 * M := by linarith [sq_nonneg x]
  have h₂ : D * z ^ 2 ≤ 4 * N := by linarith [sq_nonneg u]
  have ny := mul_nonneg hD (sq_nonneg y)
  have nz := mul_nonneg hD (sq_nonneg z)
  have h := mul_le_mul h₁ h₂ nz (ny.trans h₁)
  calc
    D ^ 2 * (y * z) ^ 2 = (D * y ^ 2) * (D * z ^ 2) := by ring
    _ ≤ (4 * M) * (4 * N) := h
    _ = 16 * (M * N) := by ring

/-- At a ramified rational prime the valuation is doubled. An odd divisor
of the doubled valuation already divides the original valuation. -/
theorem odd_divides_ramified_valuation (m v t : ℤ)
    (h : 2 * v = (2 * m + 1) * t) : (2 * m + 1) ∣ v := by
  refine ⟨v - m * t, ?_⟩
  linear_combination -m * h

end Syxtek.CohenLenstra.CriticalTorsionNorms
