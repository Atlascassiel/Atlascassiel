import Mathlib.Tactic

/-! Finite inequalities for transferring a cubic splitting estimate to prime-by-prime
quadratic rank histograms. The arithmetic estimate is a separate input. -/

namespace Syxtek.CohenLenstra.LocalizedPrimeRanks

open scoped BigOperators

private theorem cancel_energy (e c : ℝ) (hc : 0 ≤ c) (h : e ^ 2 ≤ c * e) : e ≤ c :=
  le_of_not_gt fun bad => (not_lt_of_ge h)
    (by simpa only [sq] using mul_lt_mul_of_pos_right bad (lt_of_le_of_lt hc bad))

/-- The same squared norm bound holds for the transpose of a finite real matrix. -/
theorem transpose_bound {ι κ : Type*} (p : Finset ι) (d : Finset κ)
    (a : ι → κ → ℝ) (f : κ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ w : ι → ℝ, (∑ j ∈ d, (∑ i ∈ p, w i * a i j) ^ 2) ≤
      c * ∑ i ∈ p, (w i) ^ 2) :
    (∑ i ∈ p, (∑ j ∈ d, f j * a i j) ^ 2) ≤ c * ∑ j ∈ d, (f j) ^ 2 :=
  let z (i : ι) := ∑ j ∈ d, f j * a i j
  let e := ∑ i ∈ p, (z i) ^ 2
  let v := ∑ j ∈ d, (f j) ^ 2
  have hv : 0 ≤ v := Finset.sum_nonneg fun j _ => sq_nonneg (f j)
  have exchange : e = ∑ j ∈ d, f j * ∑ i ∈ p, z i * a i j := calc
    e = ∑ i ∈ p, z i * ∑ j ∈ d, f j * a i j := by simp only [e, z, sq]
    _ = ∑ i ∈ p, ∑ j ∈ d, z i * (f j * a i j) := by simp only [Finset.mul_sum]
    _ = ∑ j ∈ d, ∑ i ∈ p, z i * (f j * a i j) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum, mul_left_comm]
  have estimate : e ^ 2 ≤ c * v * e := calc
    e ^ 2 = (∑ j ∈ d, f j * ∑ i ∈ p, z i * a i j) ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) exchange
    _ ≤ v * ∑ j ∈ d, (∑ i ∈ p, z i * a i j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq d f _
    _ ≤ v * (c * e) := mul_le_mul_of_nonneg_left (bound z) hv
    _ = _ := by ring
  cancel_energy e (c * v) (mul_nonneg hc hv) estimate

/-- Sum rank-coordinate errors with reciprocal weights before taking the square. -/
theorem weighted_histogram_bound {ι : Type*} (s : Finset ι) (u v x : ι → ℝ)
    (inverse : ∀ i ∈ s, u i * v i = 1) :
    (∑ i ∈ s, |x i|) ^ 2 ≤
      (∑ i ∈ s, (u i) ^ 2) * ∑ i ∈ s, (v i) ^ 2 * (x i) ^ 2 := calc
  _ = (∑ i ∈ s, u i * (v i * |x i|)) ^ 2 :=
    congrArg (fun t : ℝ => t ^ 2) (Finset.sum_congr rfl fun i hi =>
      by rw [← mul_assoc, inverse i hi, one_mul])
  _ ≤ (∑ i ∈ s, (u i) ^ 2) * ∑ i ∈ s, (v i * |x i|) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s u _
  _ = _ := by simp only [mul_pow, sq_abs]

/-- Rescale one observable difference to get the adjacent-rank error. -/
theorem scaled_rank_defect (p q p₀ p₁ : ℝ) (hq : q ≠ 0) (h1 : q - 1 ≠ 0) :
    q / (q - 1) ^ 2 *
      ((q - 1) * p₁ - (p / q * p₀ + (1 - 1 / q) * p₁)) =
      p₁ - p / (q - 1) ^ 2 * p₀ := by
  field_simp
  ring

/-- Recover every finite prefix of a rank law from its adjacent deficits
and its initial value, for any positive model weights. -/
theorem recover_rank_prefix (P w : ℕ → ℝ) (hw : ∀ r, w r ≠ 0) (n : ℕ) :
    (∑ r ∈ Finset.range n, (P (r+1) - w (r+1) / w r * P r) / w (r+1)) =
      P n / w n - P 0 / w 0 := calc
  _ = ∑ r ∈ Finset.range n, (P (r+1) / w (r+1) - P r / w r) :=
    Finset.sum_congr rfl fun r _ => by field_simp [hw]
  _ = _ := Finset.sum_range_sub (fun r => P r / w r) n

end Syxtek.CohenLenstra.LocalizedPrimeRanks
