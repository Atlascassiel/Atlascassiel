import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! # Powered character sums and coincidences of CM reductions -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem powered_character_collision {B : Type*} [AddCommGroup B] [Fintype B]
    (n : ℕ) (f : B → B → ℂ) :
    (∑ χ : AddChar B ℂ, ∑ x, ∑ y, f x y * χ (n • (x-y))) =
      (Fintype.card B : ℂ) * ∑ x, ∑ y, if n • (x-y) = 0 then f x y else 0 := by
  calc
    _ = ∑ x, ∑ y, f x y * (∑ χ : AddChar B ℂ, χ (n • (x-y))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [AddChar.sum_apply_eq_ite,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      split_ifs <;> ring

theorem finite_toric_projection {B I : Type*} [AddCommGroup B] [Fintype B]
    (n : ℕ) (label : B → I) (N : ℂ) :
    (∑ χ : AddChar B ℂ, ∑ x, ∑ y,
      ((if label x = label y then N else 0)-1) * χ (n • (x-y))) +
      (Fintype.card B : ℂ)^2 * (∑ t : B, if n • t = 0 then (1 : ℂ) else 0) =
    N * (Fintype.card B : ℂ) *
      ∑ x, ∑ y, if n • (x-y) = 0 ∧ label x = label y then (1 : ℂ) else 0 := by
  rw [powered_character_collision]
  have entry (x y : B) :
      (if n • (x-y) = 0 then (if label x = label y then N else 0)-1 else 0) =
      N * (if n • (x-y) = 0 ∧ label x = label y then 1 else 0) -
        (if n • (x-y) = 0 then 1 else 0) := by
    by_cases k : n • (x-y) = 0 <;> by_cases l : label x = label y <;> simp [k,l]
  have translated (x : B) : (∑ y : B, if n • (x-y) = 0 then (1 : ℂ) else 0) =
      ∑ t : B, if n • t = 0 then (1 : ℂ) else 0 := by
    let e : B ≃ B :=
      { toFun := fun y => x-y, invFun := fun y => x-y
        left_inv := fun y => by simp, right_inv := fun y => by simp }
    exact e.sum_comp (fun t => if n • t = 0 then (1 : ℂ) else 0)
  simp_rw [entry,Finset.sum_sub_distrib,← Finset.mul_sum,translated]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end Syxtek.CohenLenstra
