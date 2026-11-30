import Mathlib.Tactic

/-! # Finite discrepancy certificates for first-rank frequencies -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

private lemma capped_deficit_term (a u v T : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hT : 0 ≤ T) :
    a*(u-v) ≤ T*max (u-v) 0 + max (a-T) 0*u := by
  by_cases huv : u ≤ v
  · have lhs := mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr huv)
    have rhs : 0 ≤ T*max (u-v) 0 + max (a-T) 0*u :=
      add_nonneg (mul_nonneg hT (le_max_right _ _)) (mul_nonneg (le_max_right _ _) hu)
    exact lhs.trans rhs
  rw [max_eq_left (by linarith : 0 ≤ u-v)]
  by_cases capped : a ≤ T
  · rw [max_eq_right (sub_nonpos.mpr capped),zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right capped (by linarith)
  · rw [max_eq_left (by linarith : 0 ≤ a-T)]
    nlinarith [mul_nonneg (show 0 ≤ a-T by linarith) hv]

/-- Truncate only the model tail. A mean deficit controls variation without
any upper bound on the empirical tail. -/
theorem finite_deficit_certificate {ι : Type*} (s : Finset ι) (a u v : ι → ℝ) (T : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) (hT : 0 ≤ T) :
    (∑ i ∈ s, a i*(u i - v i)) ≤
      T*(∑ i ∈ s, max (u i-v i) 0) + ∑ i ∈ s, max (a i-T) 0*u i := by
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi => capped_deficit_term _ _ _ _ (ha i hi) (hu i hi) (hv i hi) hT)

/-- A positive weighted deficit forces one individual target below its model mass. -/
theorem individual_deficit_witness {ι : Type*} (s : Finset ι) (a u v : ι → ℝ) (d : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (deficit : d*(∑ i ∈ s, a i) < ∑ i ∈ s, a i*(u i-v i)) :
    ∃ i ∈ s, d < u i-v i := by
  by_contra! absent
  have le := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (absent i hi) (ha i hi))
  rw [mul_comm d,Finset.sum_mul] at deficit
  exact (not_lt_of_ge le) deficit

/-- One weighted sum of the adjacent-rank balance counts is exactly the
first torsion moment minus twice the sample mass. -/
theorem weighted_rank_balance (p : ℝ) (hp : 0 < p) (R : ℕ) (P : ℕ → ℝ)
    (last : P (R+1) = 0) :
    (∑ i ∈ Finset.range (R+1),
      ((p^(i+1)-1)^2 * P (i+1) - p*P i)/p^(i+1)) =
      ∑ i ∈ Finset.range (R+1), (p^i-2)*P i := by
  let Z (i : ℕ) := (p^i-1)^2 * P i / p^i
  have row (i : ℕ) : ((p^(i+1)-1)^2 * P (i+1) - p*P i)/p^(i+1) =
      (p^i-2)*P i + (Z (i+1)-Z i) := by
    dsimp [Z]
    rw [pow_succ]
    field_simp [hp.ne',pow_ne_zero i hp.ne']
    ring
  have tel (n : ℕ) : (∑ i ∈ Finset.range n, (Z (i+1)-Z i)) = Z n - Z 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  simp_rw [row]
  rw [Finset.sum_add_distrib,tel]
  simp [Z,last]

end Syxtek.CohenLenstra
