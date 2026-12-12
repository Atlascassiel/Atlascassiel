module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

namespace Syxtek.CohenLenstra.CentralProducts

theorem fourth_identity (x y : ℝ) :
    3*x^4 + y^4 - 4*x^3*y = (x-y)^2*((x+y)^2+2*x^2) := by ring

theorem linear_bound (x p q u v : ℝ) (hp : 0 < p) (h : x^4 ≤ p^3*q) :
    4*u^3*v*x ≤ 3*u^4*p + v^4*q := by
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  linarith only [fourth_identity (u*p) (v*x),
    mul_le_mul_of_nonneg_left h (show 0 ≤ v^4 by positivity),
    show 0 ≤ (u*p-v*x)^2*((u*p+v*x)^2+2*(u*p)^2) by positivity]

/-- The central estimate uses this on the nonzero terms with weights absorbed. -/
theorem sum_fourth {ι : Type*} (s : Finset ι) (x p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (h : ∀ i ∈ s, x i ^ 4 ≤ p i ^ 3 * q i)
    (hP : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, x i)^4 ≤ (∑ i ∈ s, p i)^3 * ∑ i ∈ s, q i := by
  have ht := Finset.sum_le_sum (s := s) fun i hi =>
    linear_bound (x i) (p i) (q i) (∑ j ∈ s, x j) (∑ j ∈ s, p j) (hp i hi) (h i hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  apply le_of_mul_le_mul_left _ hP
  linarith only [ht]

end Syxtek.CohenLenstra.CentralProducts

#print axioms Syxtek.CohenLenstra.CentralProducts.fourth_identity
#print axioms Syxtek.CohenLenstra.CentralProducts.linear_bound
#print axioms Syxtek.CohenLenstra.CentralProducts.sum_fourth
