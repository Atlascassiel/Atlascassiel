import Mathlib

namespace Syxtek.CohenLenstra.NormSquareclassCollisions

/-- The common factor and the separated factor have the same ambiguous power. -/
theorem common_ambiguous_power {G : Type*} [CommGroup G] (c s : G) (k : ℕ)
    (h₁ : (c*s)^k = 1) (h₂ : (c*s⁻¹)^k = 1) :
    c^k = s^k ∧ (c^k)^2 = 1 := by
  simp only [mul_pow, inv_pow, mul_inv_eq_one] at h₁ h₂
  exact ⟨h₂, by simpa only [sq, h₂] using h₁⟩

/-- The common discriminant term cancels for both orientations of the traces. -/
theorem twisted_trace_factor (f h c s x y z w : ℤ) (k : ℕ)
    (h₁ : f*x^2 + h*y^2 = 4*c^k) (h₂ : f*z^2 + h*w^2 = 4*s^k) :
    f*(w*x-y*z)*(w*x+y*z) = 4*(c^k*w^2-s^k*y^2) := by
  linear_combination w^2*h₁ - y^2*h₂

/-- A nonidentity input on each side excludes both degeneracies of the factors. -/
theorem exclude_equal_factors {G : Type*} [Group G] (c s : G)
    (h₁ : c*s ≠ 1) (h₂ : c*s⁻¹ ≠ 1) : c ≠ s ∧ c ≠ s⁻¹ := by
  exact ⟨fun h => h₂ (mul_inv_eq_one.mpr h), fun h => h₁ (mul_eq_one_iff_eq_inv.mpr h)⟩

/-- A ramification index two can be removed from an odd power divisibility test. -/
theorem odd_ramification_descent (m v : ℤ) (hv : 2*m+1 ∣ 2*v) : 2*m+1 ∣ v := by
  obtain ⟨t, ht⟩ := hv
  refine ⟨v-m*t, ?_⟩
  linear_combination -m*ht

/-- A nonzero reduced denominator gives the square root in the residue field. -/
theorem norm_residue_square {F : Type*} [Field F] (H x y : F) (hy : y ≠ 0)
    (hn : x^2 = H*y^2) : (x/y)^2 = H := by
  simpa only [div_pow] using (div_eq_iff (pow_ne_zero 2 hy)).2 hn

/-- Removing repeated labels from a nonempty fibre removes exactly the same excess. -/
theorem label_excess_loss (m b : ℕ) (hb : b ≤ m) (h₀ : b = 0 → m = 0) :
    m-1 = (b-1)+(m-b) := by
  omega

/-- A small and a large square-part cutoff balance at the sixteenth root. -/
theorem balance_exponents : (1:ℚ)-1/16 = 15/16 ∧ (3:ℚ)/4+3/16 = 15/16 := by
  norm_num

end Syxtek.CohenLenstra.NormSquareclassCollisions
