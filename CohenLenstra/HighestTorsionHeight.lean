import Mathlib

namespace Syxtek.CohenLenstra.HighestTorsionHeight

open scoped BigOperators

/-- Removing one representative costs at most one unit per remaining mark. -/
theorem weighted_excess {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι)
    (hx : x ∈ s) (h₀ : ∀ i ∈ s, 0 ≤ w i) (h₁ : ∀ i ∈ s, w i ≤ 1) :
    0 ≤ (∑ i ∈ s, w i) - w x ∧
    (∑ i ∈ s, w i) - w x ≤ ((s.card - 1 : ℕ) : ℝ) := by
  classical
  have heq : (∑ i ∈ s, w i) - w x = ∑ i ∈ s.erase x, w i := by
    linarith only [Finset.sum_erase_add s w hx]
  rw [heq]
  constructor
  · exact Finset.sum_nonneg fun i hi => h₀ i (Finset.mem_of_mem_erase hi)
  · calc
      _ ≤ ∑ _i ∈ s.erase x, (1 : ℝ) :=
        Finset.sum_le_sum fun i hi => h₁ i (Finset.mem_of_mem_erase hi)
      _ = _ := by simp [Finset.card_erase_of_mem hx]

theorem excess_le_pairs (n : ℕ) : n - 1 ≤ n.choose 2 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.choose_succ_succ]
    simp

/-- The maximum weight of the marks may be selected for x. -/
theorem weighted_excess_le_pairs {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι)
    (hx : x ∈ s) (h₀ : ∀ i ∈ s, 0 ≤ w i) (h₁ : ∀ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i) - w x ≤ (s.card.choose 2 : ℝ) := by
  exact (weighted_excess s w x hx h₀ h₁).2.trans (by exact_mod_cast excess_le_pairs s.card)

/-- The two-term ratio numerator, with an additive error in each count. -/
theorem nested_ratio_identity (main secondary scale u e₁ e₂ : ℝ)
    (hu : u ≠ 0) (hd : main + secondary * scale + e₁ ≠ 0) :
    (main / u + secondary * scale + e₂) / (main + secondary * scale + e₁) - 1/u =
      ((1 - 1/u) * secondary * scale + e₂ - e₁/u) /
        (main + secondary * scale + e₁) := by
  field_simp
  ring

theorem collision_exponent (k θ : ℝ) (hk : 0 < k + 2) :
    k / 2 - (k + 2) * θ < 1 / 2 + 1 / k ↔
      (k / 2 - (1 / 2 + 1 / k)) / (k + 2) < θ := by
  rw [div_lt_iff₀ hk]
  constructor <;> intro h <;> linarith [mul_comm θ (k + 2)]

theorem cubic_exponents :
    (1 : ℝ) - 3/20 = 17/20 ∧
    (3 : ℝ)/2 - 5*(3/20) = 3/4 ∧
    (3 : ℝ)/20 - 1/6 = -(1/60) ∧
    (7 : ℝ)/8 - (7/4)*(2/15) < 5/6 := by norm_num

theorem cubic_isolation_exponents :
    (1 : ℝ)/2 - 3/20 = 7/20 ∧
    ((7 : ℝ)/20 + 3/8)*(5/2)-1 = 13/16 ∧
    (5 : ℝ)/6 - 13/16 = 1/48 ∧ 7/20 < (3 : ℝ)/8 := by norm_num

end Syxtek.CohenLenstra.HighestTorsionHeight
