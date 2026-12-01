import Mathlib

/-! Finite exchange of subgroup and quotient counts, followed by
normalization of the ordinary field frequencies. Syxtek (@Atlascassiel). -/

namespace Syxtek.CohenLenstra.ProperQuotientBalances

open Filter
open scoped Topology BigOperators

/-- Compare two ways to count a subgroup and a quotient of prescribed
orders. The index i specifies the isomorphism type of the quotient. -/
theorem order_mass_exchange {ι : Type*} [Fintype ι]
    (c J ordinary small : ℝ) (w Q : ι → ℝ)
    (dual : c * J = ∑ i, w i * Q i) :
    c * ordinary - (∑ i, w i) * small =
      (∑ i, w i * (Q i - small)) - c * (J - ordinary) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← dual]
  ring

/-- A subsequential base frequency z is bounded by the reciprocal total
model mass once its multiples on all finite blocks are at most one. -/
theorem subsequence_scale_upper (z M : ℝ) (hm : 0 < M) (W : ℕ → ℝ)
    (weights : Tendsto W atTop (𝓝 M)) (blocks : ∀ k, W k*z ≤ 1) :
    z ≤ M⁻¹ := by
  have bound : M*z ≤ 1 := le_of_tendsto (weights.mul_const z) (Eventually.of_forall blocks)
  rw [← one_div]
  exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using bound)

/-- If all finite order blocks are proportional to a base frequency,
uniformly small tails determine that frequency. -/
theorem normalize_order_blocks (z W : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (M : ℝ) (hm : M ≠ 0) (hz : ∀ X, |z X| ≤ 1)
    (weights : Tendsto W atTop (𝓝 M))
    (finite_blocks : ∀ k, Tendsto (fun X => F k X-W k*z X) atTop (𝓝 0))
    (tails : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ∀ᶠ X in atTop, |F k X-1| < ε) :
    Tendsto z atTop (𝓝 M⁻¹) := by
  have hlim : Tendsto (fun X => M*z X) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε he
    have hthird : 0 < ε/3 := by positivity
    obtain ⟨ka,ha⟩ := tails (ε/3) hthird
    obtain ⟨kb,hb⟩ := Metric.tendsto_atTop.mp weights (ε/3) hthird
    let k := max ka kb
    have ek : |W k-M| < ε/3 := by
      simpa only [Real.dist_eq] using hb k (le_max_right ka kb)
    obtain ⟨xa,hxa⟩ := eventually_atTop.mp (ha k (le_max_left ka kb))
    obtain ⟨xb,hxb⟩ := Metric.tendsto_atTop.mp (finite_blocks k) (ε/3) hthird
    refine ⟨max xa xb,fun X hX => ?_⟩
    have ea := hxa X ((le_max_left _ _).trans hX)
    have eb := hxb X ((le_max_right _ _).trans hX)
    rw [Real.dist_eq,sub_zero] at eb
    have ec : |W k*z X-M*z X| < ε/3 := calc
      |W k*z X-M*z X| = |W k-M| * |z X| := by rw [← sub_mul,abs_mul]
      _ ≤ |W k-M| := mul_le_of_le_one_right (abs_nonneg _) (hz X)
      _ < ε/3 := ek
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(abs_lt.mp ea).1,(abs_lt.mp ea).2,
      (abs_lt.mp eb).1,(abs_lt.mp eb).2,(abs_lt.mp ec).1,(abs_lt.mp ec).2]
  have h := hlim.div_const M
  simpa [mul_div_cancel_left₀,hm,one_div] using h

end Syxtek.CohenLenstra.ProperQuotientBalances
