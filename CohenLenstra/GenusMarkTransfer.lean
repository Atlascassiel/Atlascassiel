import Mathlib.Tactic

/-! # Bounded tests on ramified divisor marks -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

/-- A bounded choice of weights on the marks cannot amplify their total discrepancy. -/
theorem genus_mark_test {ι : Type*} (S : Finset ι) (plain nonzero test : ι → ℝ)
    (bounded : ∀ i ∈ S, |test i| ≤ 1) :
    |∑ i ∈ S, test i * (nonzero i - plain i)| ≤ ∑ i ∈ S, |nonzero i - plain i| := by
  calc
    _ ≤ ∑ i ∈ S, |test i * (nonzero i - plain i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right (bounded i hi) (abs_nonneg (nonzero i - plain i))

/-- Each field with nontrivial 3-part contributes at least two nonzero characters. -/
theorem genus_mark_trivial_lower {ι : Type*} (S : Finset ι) (plain nonzero trivial : ι → ℝ)
    (bad : ∀ i ∈ S, 2 * (plain i - trivial i) ≤ nonzero i) :
    ((∑ i ∈ S, plain i) - (∑ i ∈ S, |nonzero i - plain i|)) / 2 ≤
      ∑ i ∈ S, trivial i := by
  have pointwise (i : ι) (hi : i ∈ S) :
      plain i - |nonzero i - plain i| ≤ 2*trivial i := by
    linarith [bad i hi, le_abs_self (nonzero i - plain i)]
  have whole := Finset.sum_le_sum pointwise
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at whole
  linarith

/-- Excluding two bad projections with leading means one half and one sixth. -/
theorem biquadratic_last_factor {total good imaginary real err₁ err₂ : ℝ}
    (union_bound : total - imaginary - real ≤ good)
    (hi : imaginary ≤ total/2 + err₁) (hr : real ≤ total/6 + err₂) :
    total/3 - err₁ - err₂ ≤ good := by linarith

end Syxtek.CohenLenstra
