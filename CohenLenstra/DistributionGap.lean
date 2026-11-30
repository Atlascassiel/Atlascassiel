import Mathlib.Tactic

/-! # Detect an underrepresented group from a one-sided mean discrepancy -/

namespace Syxtek.CohenLenstra

/-- Only the predicted weighted tail needs an upper bound. The empirical
mean can include arbitrarily large observations outside the finite set. -/
theorem finite_type_deficit_bound {ι : Type*} (s : Finset ι) (weight model empirical : ι → ℝ)
    (modelMean empiricalMean tail ε : ℝ) (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hm : modelMean ≤ (∑ i ∈ s, weight i * model i) + tail)
    (he : (∑ i ∈ s, weight i * empirical i) ≤ empiricalMean)
    (point : ∀ i ∈ s, model i-empirical i ≤ ε) :
    modelMean-empiricalMean ≤ (∑ i ∈ s, weight i)*ε+tail := by
  have h := Finset.sum_le_sum (s := s) fun i hi => mul_le_mul_of_nonneg_left (point i hi) (hw i hi)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h
  linarith

theorem exists_underrepresented_type {ι : Type*} (s : Finset ι) (weight model empirical : ι → ℝ)
    (modelMean empiricalMean tail ε : ℝ) (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hm : modelMean ≤ (∑ i ∈ s, weight i * model i) + tail)
    (he : (∑ i ∈ s, weight i * empirical i) ≤ empiricalMean)
    (gap : (∑ i ∈ s, weight i)*ε+tail < modelMean-empiricalMean) :
    ∃ i ∈ s, ε < model i-empirical i := by
  by_contra! h
  exact (not_lt_of_ge (finite_type_deficit_bound s weight model empirical modelMean empiricalMean
    tail ε hw hm he h)) gap

end Syxtek.CohenLenstra
