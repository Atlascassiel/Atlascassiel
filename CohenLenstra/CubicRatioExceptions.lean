module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Real.Basic

public section

open scoped BigOperators

namespace Syxtek.CohenLenstra.CubicRatioExceptions

/-- Shifting a nonnegative counting table by a permutation cannot increase its collision mass. -/
theorem shifted_collision_le {I : Type*} [Fintype I] (e : Equiv.Perm I) (f : I → ℝ) :
    (∑ i, f i * f (e i)) ≤ ∑ i, (f i)^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun i => f i * f (e i))
    (g := fun i => ((f i)^2 + (f (e i))^2)/2)
    (fun i _ => by nlinarith [sq_nonneg (f i - f (e i))])
  have he : (∑ i, (f (e i))^2) = ∑ i, (f i)^2 := Equiv.sum_comp e (fun i => (f i)^2)
  calc
    (∑ i, f i * f (e i)) ≤ ∑ i, ((f i)^2 + (f (e i))^2)/2 := h
    _ = ∑ i, (f i)^2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, he]
      ring

/-- Eliminate the primary coordinate v between two of the field equations. -/
theorem pair_eliminant {R : Type*} [CommRing R] (a b v x y z A B M : R)
    (h₁ : a*y*z - v*x^2 = A*M) (h₂ : b*x*z - v*y^2 = B*M) :
    z*(a*y^3-b*x^3) = M*(A*y^2-B*x^2) := by
  linear_combination y^2*h₁ - x^2*h₂

/-- Alignment with a rational cube direction forces the two generator coordinates to scale together. -/
theorem aligned_generators {K : Type*} [Field K] (a v x z t A B M u w₁ w₂ : K)
    (hM : M ≠ 0) (hv : v ≠ 0)
    (h₁ : a*(t*x)*z - v*x^2 = A*M)
    (h₂ : (t^3*a)*x*z - v*(t*x)^2 = B*M)
    (hw₁ : 2*A*x = v*w₁-u*a)
    (hw₂ : 2*B*(t*x) = v*w₂-u*(t^3*a)) :
    B = t^2*A ∧ w₂ = t^3*w₁ := by
  have hY : B = t^2*A := by
    apply mul_right_cancel₀ hM
    linear_combination t^2*h₁ - h₂
  rw [hY] at hw₂
  refine ⟨hY, ?_⟩
  apply mul_left_cancel₀ hv
  linear_combination t^3*hw₁ - hw₂

end Syxtek.CohenLenstra.CubicRatioExceptions

#print axioms Syxtek.CohenLenstra.CubicRatioExceptions.shifted_collision_le
#print axioms Syxtek.CohenLenstra.CubicRatioExceptions.pair_eliminant
#print axioms Syxtek.CohenLenstra.CubicRatioExceptions.aligned_generators
