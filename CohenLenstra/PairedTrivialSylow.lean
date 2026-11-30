import Mathlib.Tactic

/-! # A finite identity for simultaneous trivial 3-Sylow subgroups -/

namespace Syxtek.CohenLenstra

open Filter
open scoped BigOperators Topology

/-- Here u and v count cubic companions of two quadratic fields. -/
theorem paired_zero_indicator (u v : ℕ) :
    (if u = 0 ∧ v = 0 then (1 : ℝ) else 0) - (if 0 < u ∧ 0 < v then 1 else 0) =
    1 - (u : ℝ) - v + ((u-1 : ℕ) : ℝ) + ((v-1 : ℕ) : ℝ) := by
  cases u <;> cases v
  all_goals simp
  all_goals ring

theorem paired_zero_lower {ι : Type*} (S : Finset ι) (a b : ι → ℕ) :
    (∑ i ∈ S, (1 - (a i : ℝ) - (b i : ℝ))) ≤ ∑ i ∈ S,
      ((if a i = 0 ∧ b i = 0 then (1 : ℝ) else 0) -
        (if 0 < a i ∧ 0 < b i then 1 else 0)) := by
  apply Finset.sum_le_sum
  intro i _
  rw [paired_zero_indicator]
  linarith [Nat.cast_nonneg (α := ℝ) (a i-1),
    Nat.cast_nonneg (α := ℝ) (b i-1)]

theorem lower_from_secondary_term {main gap scale : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hscale : ∀ᶠ X in atTop, 0 < scale X)
    (hlower : ∀ᶠ X in atTop, main X ≤ gap X)
    (hasLimit : Tendsto (fun X => main X / scale X) atTop (𝓝 c)) :
    ∀ᶠ X in atTop, (c/2) * scale X ≤ gap X := by
  have half : c / 2 < c := by linarith
  filter_upwards [hscale, hlower, (tendsto_order.1 hasLimit).1 (c/2) half] with X pos le est
  exact (lt_div_iff₀ pos |>.mp est).le.trans le

/-- This union bound also permits a different rank threshold for every field. -/
theorem all_below_indicator {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (count threshold : ι → ℕ) (hpos : ∀ i ∈ S, 0 < threshold i) :
    1 - ∑ i ∈ S, (count i : ℝ) / threshold i ≤
      if ∀ i ∈ S, count i < threshold i then (1 : ℝ) else 0 := by
  classical
  have nonneg (i : ι) : 0 ≤ (count i : ℝ) / threshold i := by positivity
  by_cases h : ∀ i ∈ S, count i < threshold i
  · rw [if_pos h]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ S) => nonneg i)]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hcount⟩ := h
    have ht : 0 < (threshold i : ℝ) := by exact_mod_cast hpos i hi
    have hone : 1 ≤ (count i : ℝ) / threshold i := by
      apply (le_div_iff₀ ht).2
      simpa using (show (threshold i : ℝ) ≤ count i by exact_mod_cast hcount)
    have hsum := Finset.single_le_sum (f := fun j => (count j : ℝ) / threshold j)
      (fun j (_ : j ∈ S) => nonneg j) hi
    linarith

theorem shifted_product_norm (n h : ℤ) :
    (2*n+h)^2 - 4*n*(n+h) = h^2 := by ring

end Syxtek.CohenLenstra
