import Mathlib.Tactic

/-! Counting fields in the escalatory case of Scholz reflection.
Syxtek (@Atlascassiel), with Codex. The arithmetic inputs are Scholz's
theorem, Hasse's cubic correspondence and the local counts of Bhargava,
Taniguchi and Thorne. -/

namespace Syxtek.CohenLenstra.ScholzJumpCounts

open scoped BigOperators Classical

/-- Each jump contributes one to the signed cubic count; each equal-rank
field contributes minus twice its real cubic count. -/
theorem count_unweighted_jumps {ι : Type*} (S : Finset ι) (m n : ι → ℝ)
    (jump : ι → Prop) [DecidablePred jump]
    (mirror : ∀ i ∈ S, 1+2*m i = if jump i then 3*(1+2*n i) else 1+2*n i) :
    (∑ i ∈ S, if jump i then (1 : ℝ) else 0) =
      (∑ i ∈ S, m i) - 3*(∑ i ∈ S, n i) + 2*(∑ i ∈ S, if jump i then 0 else n i) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := mirror i hi
  by_cases hj : jump i <;> simp only [hj,ite_true,ite_false] at h ⊢ <;> linarith

theorem lower_jump_count {ι : Type*} (S : Finset ι) (m n : ι → ℝ)
    (jump : ι → Prop) [DecidablePred jump] (hn : ∀ i ∈ S, 0 ≤ n i)
    (mirror : ∀ i ∈ S, 1+2*m i = if jump i then 3*(1+2*n i) else 1+2*n i) :
    (∑ i ∈ S, m i) - 3*(∑ i ∈ S, n i) ≤ ∑ i ∈ S, if jump i then (1 : ℝ) else 0 := by
  rw [count_unweighted_jumps S m n jump mirror]
  have h : 0 ≤ ∑ i ∈ S, if jump i then 0 else n i := Finset.sum_nonneg fun i hi =>
    by split <;> first | exact le_rfl | exact hn i hi
  linarith

/-- The two unramified quadratic signs have the same secondary mass. -/
theorem local_sign_masses (t : ℝ) :
    (1+t)^3/6 + (1+t^3)/3 = (1+t)*(1+t^2)/2 := by ring

/-- Both separated 3-adic coefficients are positive. The ratio of the
unramified to ramified mass is 3*(1+t^2)/(1+t), where t=1/z. -/
theorem local_jump_signs (z t : ℝ) (hz : 1 < z) (hz3 : z^3=3)
    (ht : 0 < t) (ht1 : t < 1) :
    z < 3*(1+t^2)/(1+t) ∧ 3*(1+t^2)/(1+t) < 3*z := by
  have zlt : z < 3/2 := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z^2+3/2*z+(3/2)^2 by positivity)
    nlinarith
  have denom : 0 < 1+t := by positivity
  have tlt : t^2 < t := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  constructor
  · apply (lt_div_iff₀ denom).mpr
    nlinarith [mul_pos (sub_pos.mpr zlt) denom,sq_nonneg t]
  · apply (div_lt_iff₀ denom).mpr
    nlinarith [mul_pos (sub_pos.mpr hz) denom]

/-- In a cell described only by local splitting, a rule must make at
least one error per disjoint opposite pair. Choosing the majority of the
two counted classes attains the bound on those two classes. -/
theorem minimum_local_errors {ι : Type*} (S : Finset ι) (trivialCount jumpCount : ι → ℕ) :
    (∀ rule : ι → Bool, ∑ i ∈ S, min (trivialCount i) (jumpCount i) ≤
      ∑ i ∈ S, if rule i = true then trivialCount i else jumpCount i) ∧
    (∃ rule : ι → Bool, ∑ i ∈ S, min (trivialCount i) (jumpCount i) =
      ∑ i ∈ S, if rule i = true then trivialCount i else jumpCount i) := by
  constructor
  · intro rule
    apply Finset.sum_le_sum
    intro i _
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  · refine ⟨fun i => decide (trivialCount i ≤ jumpCount i), Finset.sum_congr rfl ?_⟩
    intro i _
    by_cases h : trivialCount i ≤ jumpCount i
    · simp [h]
    · simp [h,min_eq_right (le_of_not_ge h)]

end Syxtek.CohenLenstra.ScholzJumpCounts
