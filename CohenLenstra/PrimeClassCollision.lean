import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! # A count of coincidences between two finite lists of ideal classes -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem class_histogram_collision {B : Type*} [AddCommGroup B] [Fintype B] (f g : B → ℂ) :
    (∑ χ : AddChar B ℂ, (∑ x, f x * χ x) * (∑ y, g y * χ (-y))) =
      (Fintype.card B : ℂ) * ∑ x, f x * g x := by
  calc
    _ = ∑ χ : AddChar B ℂ, ∑ x, ∑ y, f x * g y * χ (x + -y) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [AddChar.map_add_eq_mul]
      ring
    _ = ∑ x, ∑ y, f x * g y * (∑ χ : AddChar B ℂ, χ (x + -y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp [AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero, mul_ite, mul_comm]

end Syxtek.CohenLenstra
