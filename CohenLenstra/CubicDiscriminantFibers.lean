import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # Polynomial discriminants and the number of distinct fields -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

/-- The scaling converts two monogenic cubic discriminants to the same
difference of a cube and a square used in the collision bound. -/
theorem cubic_discriminant_rescaling (u v : ℤ) :
    (12*u)^3 - (108*v)^2 = 432 * (4*u^3-27*v^2) := by ring

/-- A large square dividing a represented discriminant gives a solution to
a binary norm equation of fixed nonzero norm. -/
theorem cubic_square_norm {u v t p k : ℤ}
    (h : 27*v^2-4*u^3 = k*(t*p)^2) :
    (27*v)^2 - 27*k*(t*p)^2 = 108*u^3 := by
  nlinarith only [h]

/-- Applied to the set of represented discriminants, this bounds the
number of triples by the number of distinct fields and the collision count. -/
theorem distinct_discriminant_bound {ι : Type*} (s : Finset ι) (count : ι → ℝ) :
    (∑ d ∈ s, count d)^2 ≤ (s.card : ℝ) *
      ((∑ d ∈ s, count d) + ∑ d ∈ s, count d * (count d - 1)) := by
  have h : ∑ d ∈ s, count d ^ 2 =
      (∑ d ∈ s, count d) + ∑ d ∈ s, count d * (count d - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [← h]
  exact sq_sum_le_card_mul_sum_sq

end Syxtek.CohenLenstra
