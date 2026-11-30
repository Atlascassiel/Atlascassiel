import Mathlib

/-! Finite variation identities for the ordinary and character-marked samples. -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

/-- Aggregating opposite signed masses loses exactly their overlap in each bin. -/
theorem variation_loss_in_bins {I : Type*} (s : Finset I) (a b : I → ℝ)
    (balanced : ∑ i ∈ s, a i = ∑ i ∈ s, b i) :
    (∑ i ∈ s, |a i-b i|)/2 =
      (∑ i ∈ s, a i) - ∑ i ∈ s, min (a i) (b i) := by
  have point (i : I) : |a i-b i| = a i + b i - 2 * min (a i) (b i) := by
    rcases le_total (a i) (b i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [point]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- With a gap between zero and the positive weights, full variation
recovers the number of fields of weight zero. -/
theorem full_variation_counts_trivial {I : Type*} (s : Finset I) (w : I → ℝ)
    {mean : ℝ} (positive : 0 < mean)
    (total : ∑ i ∈ s, w i = s.card * mean)
    (gap : ∀ i ∈ s, w i = 0 ∨ mean ≤ w i) :
    (∑ i ∈ s, |w i - mean|) =
      2 * mean * (s.filter (fun i => w i = 0)).card := by
  classical
  have point : ∀ i ∈ s, |w i - mean| =
      (w i - mean) + (if w i = 0 then 2*mean else 0) := by
    intro i hi
    by_cases zero : w i = 0
    · simp [zero, abs_of_pos positive]
      ring
    · rw [if_neg zero, add_zero, abs_of_nonneg (sub_nonneg.mpr ((gap i hi).resolve_left zero))]
  rw [Finset.sum_congr rfl point, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    total, Finset.sum_const, nsmul_eq_mul, sub_self, zero_add]
  rw [← Finset.sum_filter]
  simp [mul_comm]

end Syxtek.CohenLenstra
