import Mathlib

namespace Syxtek.CohenLenstra.InertCubicRadicals

/-- The central coordinate of a reflected group element survives conjugation. -/
theorem reflection_cross_terms {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (b : V →+ V →+ W) (h : ∀ v, b v v = 0) (x y : V) :
    b y x + b (y + x) y = 0 := by
  have hxy := h (x + y)
  simp only [map_add, AddMonoidHom.add_apply, h, zero_add, add_zero] at hxy ⊢
  simpa [add_comm] using hxy

/-- The Gaussian binomial via the subspace Pascal recurrence. -/
def gaussian (q : ℚ) : ℕ → ℕ → ℚ
  | 0, j => if j = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, j + 1 => q ^ (j + 1) * gaussian q n (j + 1) + gaussian q n j

def alternatingWeight (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => -(q ^ j * alternatingWeight q j)

@[simp] theorem gaussian_zero (q : ℚ) (n : ℕ) : gaussian q n 0 = 1 := by
  cases n <;> simp [gaussian]

theorem gaussian_above (q : ℚ) {n j : ℕ} (hj : n < j) : gaussian q n j = 0 := by
  induction n generalizing j with
  | zero => simp [gaussian, Nat.ne_of_gt hj]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => simp [gaussian, ih (show n < j + 1 by omega), ih (show n < j by omega)]

/-- The exact remainder after truncating the alternating Gaussian sum. -/
theorem partial_gaussian (q : ℚ) (n j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), alternatingWeight q i * gaussian q (n + 1) i =
      alternatingWeight q j * q ^ j * gaussian q n j := by
  induction j with
  | zero => simp [alternatingWeight]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [alternatingWeight, gaussian]
    ring

theorem full_gaussian_cancellation (q : ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), alternatingWeight q i * gaussian q (n + 1) i = 0 := by
  rw [partial_gaussian q n (n + 1), gaussian_above q (Nat.lt_succ_self n), mul_zero]

def productWeight (q x : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => (x - q ^ j) * productWeight q x j

/-- This finite convolution evaluates the conditional second moment. -/
theorem gaussian_product_sum (q x : ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), gaussian q n i * productWeight q x i = x ^ n := by
  induction n with
  | zero => simp [productWeight]
  | succ n ih =>
    have row (j : ℕ) :
        ∑ i ∈ Finset.range (j + 1), gaussian q (n + 1) i * productWeight q x i =
          (∑ i ∈ Finset.range (j + 1), q ^ i * gaussian q n i * productWeight q x i) +
          ∑ i ∈ Finset.range j, gaussian q n i * productWeight q x (i + 1) := by
      induction j with
      | zero => simp [productWeight]
      | succ j hj =>
        rw [Finset.sum_range_succ (fun i => gaussian q (n + 1) i * productWeight q x i) (j + 1),
          hj, Finset.sum_range_succ (fun i => q ^ i * gaussian q n i * productWeight q x i) (j + 1),
          Finset.sum_range_succ (fun i => gaussian q n i * productWeight q x (i + 1)) j]
        simp only [gaussian]
        ring
    rw [row (n + 1), Finset.sum_range_succ (fun i => q ^ i * gaussian q n i * productWeight q x i)
      (n + 1), gaussian_above q (Nat.lt_succ_self n)]
    simp only [mul_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ Finset.range (n + 1), x * (gaussian q n i * productWeight q x i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [productWeight]
        ring
      _ = x ^ (n + 1) := by rw [← Finset.mul_sum, ih, pow_succ, mul_comm]

/-- The sharp linear bound on the contribution of a positive even 3-rank. -/
theorem variance_three (t h : ℚ) (ht : 3 ≤ t) (hh : h ≤ 2 * t / 3) :
    2 * h ≤ 1 + 3 * (t ^ 2 - 1) / 8 := by
  have prod := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 9 * t - 5 by linarith)
  nlinarith

end Syxtek.CohenLenstra.InertCubicRadicals
