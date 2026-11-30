import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # A finite certificate for a signed error in two adjacent ranks -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

/-- Summing a weighted adjacent difference leaves only its two endpoints. -/
theorem adjacent_sum_by_parts (a b x : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (a j*b (j+1)-b j)*x j) =
      (∑ j ∈ Finset.range n, b (j+1)*(a j*x j-x (j+1))) + b n*x n - b 0*x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

/-- The mean deficit gives a lower bound on the largest signed adjacent error.
The coefficient is zero at the ends, so no bound on a missing rank is required. -/
theorem finite_adjacent_mean_certificate (a b x score : ℕ → ℝ) (n : ℕ) (center d : ℝ)
    (mass : ∑ j ∈ Finset.range n, x j = 1) (first : b 0 = 0) (last : b n = 0)
    (rec : ∀ j < n, center-score j = a j*b (j+1)-b j)
    (pos : ∀ j < n, 0 ≤ b (j+1))
    (bound : ∀ j < n, 0 < b (j+1) → a j*x j-x (j+1) ≤ d) :
    center - (∑ j ∈ Finset.range n, score j*x j) ≤
      (∑ j ∈ Finset.range n, b (j+1))*d := by
  calc
    center - (∑ j ∈ Finset.range n, score j*x j) =
        ∑ j ∈ Finset.range n, (center-score j)*x j := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,mass,mul_one]
    _ = ∑ j ∈ Finset.range n, (a j*b (j+1)-b j)*x j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [rec j (Finset.mem_range.mp hj)]
    _ = ∑ j ∈ Finset.range n, b (j+1)*(a j*x j-x (j+1)) := by
      rw [adjacent_sum_by_parts,first,last]
      ring
    _ ≤ ∑ j ∈ Finset.range n, b (j+1)*d := by
      apply Finset.sum_le_sum
      intro j hj
      have hi := Finset.mem_range.mp hj
      rcases (pos j hi).eq_or_lt with zero | positive
      · simp [←zero]
      · exact mul_le_mul_of_nonneg_left (bound j hi positive) positive.le
    _ = _ := (Finset.sum_mul _ _ _).symm

end Syxtek.CohenLenstra
