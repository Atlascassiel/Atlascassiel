import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic

namespace Syxtek.CohenLenstra.BalancedCubicMeans

theorem complementary_word_mean (u v : ℝ) (hs : u + v = 1) (t : ℕ) :
    (u ^ t * v ^ (t + 1) + u ^ (t + 1) * v ^ t) / 2 = (u * v) ^ t / 2 := by
  calc
    _ = u ^ t * v ^ t * (u + v) / 2 := by rw [pow_succ, pow_succ]; ring
    _ = _ := by rw [hs, mul_pow, mul_one]

theorem paired_bias_loss (b : ℝ) (hb : b ^ 2 ≤ 1) (t : ℕ) :
    0 ≤ 1 - (1 - b ^ 2) ^ t ∧ 1 - (1 - b ^ 2) ^ t ≤ (t : ℝ) * b ^ 2 := by
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hb) (by linarith [sq_nonneg b]))
  · have h := one_add_le_pow_of_two_add_nonneg (a := -(b ^ 2)) (by linarith : 0 ≤ 2 + -(b ^ 2)) t
    simp only [← sub_eq_add_neg, mul_neg] at h
    linarith

theorem weighted_paired_loss {ι : Type*} (s : Finset ι) (m b : ι → ℝ) (t : ℕ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hb : ∀ i ∈ s, (b i) ^ 2 ≤ 1) :
    0 ≤ ∑ i ∈ s, m i * (1 - (1 - (b i) ^ 2) ^ t) ∧
    (∑ i ∈ s, m i * (1 - (1 - (b i) ^ 2) ^ t)) ≤
      (t : ℝ) * ∑ i ∈ s, m i * (b i) ^ 2 := by
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hm i hi) (paired_bias_loss _ (hb i hi) t).1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ m i * ((t : ℝ) * (b i) ^ 2) :=
        mul_le_mul_of_nonneg_left (paired_bias_loss _ (hb i hi) t).2 (hm i hi)
      _ = _ := by ring

end Syxtek.CohenLenstra.BalancedCubicMeans
