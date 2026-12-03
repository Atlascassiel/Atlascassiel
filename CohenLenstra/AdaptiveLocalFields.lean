import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Syxtek.CohenLenstra.AdaptiveLocalFields

open scoped BigOperators Classical

theorem split_inert_secondary {R : Type*} [CommRing R] (u : R) :
    (1+u)^3 + 2*(1+u^3) = 3*(1+u)*(1+u^2) := by ring

theorem ramification_tilt_ge_one (u : ℝ) (hu : 0 ≤ u) (h1 : u ≤ 1) :
    1 ≤ (1+u)/(1+u^2) := by
  apply (le_div_iff₀ (by positivity : 0 < (1:ℝ)+u^2)).2
  nlinarith [mul_nonneg hu (sub_nonneg.mpr h1)]

theorem rank_threshold_count {K : Type*} (s : Finset K) (weight : K → ℕ) (cut : ℕ) :
    cut * (s.filter (fun k => cut ≤ weight k)).card ≤ ∑ k ∈ s, weight k := by
  calc
    _ = ∑ _k ∈ s.filter (fun k => cut ≤ weight k), cut := by simp [Nat.mul_comm]
    _ ≤ ∑ k ∈ s.filter (fun k => cut ≤ weight k), weight k :=
      Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun _ _ _ => Nat.zero_le _)

theorem indistinguishable_leaf {K O : Type*} (s : Finset K) (trace : K → O)
    (target : K → Bool) (predict : O → Bool) (leaf : O) :
    min (s.filter (fun k => trace k = leaf ∧ target k = true)).card
        (s.filter (fun k => trace k = leaf ∧ target k = false)).card ≤
      (s.filter (fun k => predict (trace k) ≠ target k)).card := by
  cases hp : predict leaf with
  | false =>
    apply (min_le_left ..).trans
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hs, he, ht⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hs, by simp [he, hp, ht]⟩
  | true =>
    apply (min_le_right ..).trans
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hs, he, ht⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hs, by simp [he, hp, ht]⟩

theorem majority_is_optimal {I : Type*} (s : Finset I) (yes no : I → ℕ)
    (chooseYes : I → Bool) (h : ∀ i ∈ s, no i ≤ yes i) :
    ∑ i ∈ s, no i ≤ ∑ i ∈ s, if chooseYes i then no i else yes i := by
  apply Finset.sum_le_sum
  intro i hi
  cases chooseYes i with
  | false => exact h i hi
  | true => exact le_rfl

theorem rank_excess_identity (r : ℕ) :
    2 * (if r = 0 then (1 : ℤ) else 0) =
      2 - ((3 : ℤ)^r-1) + (if 2 ≤ r then (3 : ℤ)^r-3 else 0) := by
  rcases r with _ | (_ | r)
  · norm_num
  · norm_num
  · have h : 2 ≤ r+1+1 := by omega
    simp [h]
    ring

end Syxtek.CohenLenstra.AdaptiveLocalFields
