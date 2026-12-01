import Mathlib.Tactic

/-! Interpolation at the possible ranks of a finite abelian p-group. -/
namespace Syxtek.CohenLenstra.RankMomentEnvelope

open scoped BigOperators

/-- The polynomial is one at the specified rank and zero at the other sampled ranks. -/
noncomputable def cardinalWeight (p j k r : ℕ) : ℝ :=
  ∏ i ∈ (Finset.range (k+1)).erase j,
    (((p : ℝ)^r - (p : ℝ)^i) / ((p : ℝ)^j - (p : ℝ)^i))

theorem interpolates_rank {p j k r : ℕ} (hp : 1 < p) (hr : r ≤ k) :
    cardinalWeight p j k r = (if r = j then 1 else 0) := by
  classical
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  by_cases eq : r = j
  · subst r
    simp only [cardinalWeight]
    apply Finset.prod_eq_one
    intro i hi
    exact div_self (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hi).1
      ((pow_right_injective₀ (by linarith) h.ne' e).symm)))
  · simp only [if_neg eq, cardinalWeight]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨eq, Finset.mem_range.mpr (by omega)⟩)
      (by simp)

/-- On ranks above the cutoff every numerator is positive. Flipping the denominator
for each interpolation node greater than the target gives the sign of the error. -/
theorem tail_product_positive {p j k r : ℕ} (hp : 1 < p) (hkr : k < r) :
    0 < ∏ i ∈ (Finset.range (k+1)).erase j,
      (((p : ℝ)^r - (p : ℝ)^i) / |(p : ℝ)^j - (p : ℝ)^i|) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  apply Finset.prod_pos
  intro i hi
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  have hi' := Finset.mem_range.mp hi
  apply div_pos (sub_pos.mpr (pow_lt_pow_right₀ h (by omega)))
  exact abs_pos.mpr (sub_ne_zero.mpr (fun e => hne
    ((pow_right_injective₀ (by linarith) h.ne' e).symm)))

/-- Each successive interpolation node above j contributes one negative factor on the tail. -/
theorem next_node {p j k r : ℕ} (hj : j ≤ k) :
    cardinalWeight p j (k+1) r = cardinalWeight p j k r *
      (((p : ℝ)^r - (p : ℝ)^(k+1)) / ((p : ℝ)^j - (p : ℝ)^(k+1))) := by
  classical
  unfold cardinalWeight
  rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega : k+1 ≠ j)]
  rw [Finset.prod_insert (by simp)]
  ring

theorem signed_tail {p j r : ℕ} (hp : 1 < p) (d : ℕ) (hkr : j+d < r) :
    0 < (-1 : ℝ)^d * cardinalWeight p j (j+d) r := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul, cardinalWeight]
    apply Finset.prod_pos
    intro i hi
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have ht := Finset.mem_range.mp hi
    exact div_pos (sub_pos.mpr (pow_lt_pow_right₀ h (by omega)))
      (sub_pos.mpr (pow_lt_pow_right₀ h (by omega)))
  | succ d ih =>
    have prior := ih (by omega)
    change 0 < (-1 : ℝ)^(d+1) * cardinalWeight p j ((j+d)+1) r
    rw [next_node (p := p) (j := j) (k := j+d) (by omega), pow_succ]
    have neg : (((p : ℝ)^r - (p : ℝ)^(j+d+1)) /
        ((p : ℝ)^j - (p : ℝ)^(j+d+1))) < 0 :=
      div_neg_of_pos_of_neg (sub_pos.mpr (pow_lt_pow_right₀ h (by omega)))
        (sub_neg.mpr (pow_lt_pow_right₀ h (by omega)))
    nlinarith only [mul_pos prior (neg_pos.mpr neg)]

/-- An actual rank at least two adds at least p to the first-moment lower bound's
unnormalized error. The input x is the cardinality of the p-torsion. -/
theorem first_moment_slack {p x : ℝ} (hp : 1 < p) (hx : p^2 ≤ x) :
    p ≤ (x-p)/(p-1) := by
  apply (le_div_iff₀ (by linarith : 0 < p-1)).2
  nlinarith

/-- Dividing the Lagrange weight by the highest surjection polynomial leaves a
single reciprocal. This identifies the one-high-rank component of a moment law. -/
theorem tail_resolvent {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) (hj : j ∈ s)
    (a : ι → ℝ) (x : ℝ) (hx : ∀ i ∈ s, x ≠ a i) (ha : Function.Injective a) :
    (∏ i ∈ s.erase j, ((x-a i)/(a j-a i))) / (∏ i ∈ s, (x-a i)) =
      1 / ((x-a j) * ∏ i ∈ s.erase j, (a j-a i)) := by
  have hu : (∏ i ∈ s.erase j, (x-a i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i hi => sub_ne_zero.mpr (hx i (Finset.mem_erase.mp hi).2))
  have hv : (∏ i ∈ s.erase j, (a j-a i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun _ hi => sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hi).1 (ha e).symm))
  have hjx := sub_ne_zero.mpr (hx j hj)
  rw [Finset.prod_div_distrib, ← Finset.mul_prod_erase s (fun i => x-a i) hj]
  field_simp

theorem lift_count_cancellation (lifts elementary : ℕ) (h : 0 < lifts) :
    ((lifts * elementary : ℕ) : ℚ) / lifts = elementary := by
  have hn : (lifts : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast
  field_simp

end Syxtek.CohenLenstra.RankMomentEnvelope
