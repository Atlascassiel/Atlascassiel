import Mathlib

namespace Syxtek.CohenLenstra.MarkedQuotientFilter

theorem squared_factor_bound {v z : ℝ} (hv : 1 < v) (hz : 0 ≤ z) (h : v*z ≤ 1) :
    ((v*z-1)/(v-1))^2 ≤ (1/(v-1))^2 := by
  rw [div_pow, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hlo := mul_nonneg (by linarith : 0 ≤ v) hz
  nlinarith [mul_nonneg hlo (sub_nonneg.mpr h)]

theorem enough_factors {ι : Type*} (s : Finset ι) (v : ι → ℝ) (z : ℝ)
    (hz : 0 ≤ z) (hpos : ∀ i ∈ s, 1 < v i) (hsmall : ∀ i ∈ s, v i*z ≤ 1) :
    ∏ i ∈ s, ((v i*z-1)/(v i-1))^2 ≤ ∏ i ∈ s, (1/(v i-1))^2 := by
  exact Finset.prod_le_prod (fun i _ => sq_nonneg _) fun i hi =>
    squared_factor_bound (hpos i hi) hz (hsmall i hi)

theorem marked_error {n z P C B : ℝ} (d : ℕ) (hn : 0 ≤ n) (hz : 0 ≤ z)
    (hcount : n*z^d ≤ C) (hf : P^2 ≤ B) : n*z^d*P^2 ≤ C*B := by
  exact mul_le_mul hcount hf (sq_nonneg _) ((mul_nonneg hn (pow_nonneg hz d)).trans hcount)

theorem integer_recovery (n : ℕ) (w u : ℝ) (hlo : (n : ℝ) ≤ w)
    (hhi : w - n ≤ u) (hu : u < 1) : ⌊w⌋ = (n : ℤ) := by
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨hlo, by linarith⟩

end Syxtek.CohenLenstra.MarkedQuotientFilter
