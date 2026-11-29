import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jacobi product corrections in characteristic nine

Truncating Jacobi's product for the theta series gives a finite product of
factors of the form (1 - e) (1 + o)². Its cube factors into the product
with cubed inputs and one sum. The identity holds, for example, for formal
power series over ZMod 9. The class-number interpretation is separate.
-/

namespace Syxtek.CohenLenstra

open scoped BigOperators

variable {R ι : Type*} [CommRing R] [CharP R 9]

private lemma corrections_mul (x y : R) :
    (1+3*x)*(1+3*y) = 1+3*(x+y) := by
  have hz : (9 : R) = 0 := CharP.cast_eq_zero R 9
  linear_combination x*y*hz

lemma prod_three_corrections (S : Finset ι) (f : ι → R) :
    ∏ i ∈ S, (1+3*f i) = 1+3*∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, corrections_mul]

/-- The cube of a finite Jacobi product, with its linear correction.
The hypotheses specify the Lambert series for its even and odd factors
without requiring a division operation on the coefficient ring. -/
theorem jacobi_cube_mod_nine (S : Finset ι) (e o u v : ι → R)
    (he : ∀ i ∈ S, (1-e i^3)*u i = e i-e i^2)
    (ho : ∀ i ∈ S, (1+o i^3)*v i = o i+o i^2) :
    (∏ i ∈ S, (1-e i)*(1+o i)^2)^3 =
      (∏ i ∈ S, (1-e i^3)*(1+o i^3)^2) *
        (1+3*∑ i ∈ S, (-u i+2*v i)) := by
  have localCube (i : ι) (hi : i ∈ S) :
      ((1-e i)*(1+o i)^2)^3 =
        ((1-e i^3)*(1+o i^3)^2)*(1+3*(-u i+2*v i)) := by
    have minus : (1-e i)^3 = (1-e i^3)*(1+3*(-u i)) := by
      linear_combination 3*(he i hi)
    have plus : (1+o i)^3 = (1+o i^3)*(1+3*v i) := by
      linear_combination -3*(ho i hi)
    calc
      _ = (1-e i)^3 * ((1+o i)^3)^2 := by ring
      _ = ((1-e i^3)*(1+o i^3)^2) * ((1+3*(-u i))*((1+3*v i)*(1+3*v i))) := by
        rw [minus, plus]
        ring
      _ = _ := by rw [corrections_mul (v i) (v i), corrections_mul]; ring
  calc
    _ = ∏ i ∈ S, ((1-e i)*(1+o i)^2)^3 := by rw [Finset.prod_pow]
    _ = ∏ i ∈ S, (((1-e i^3)*(1+o i^3)^2)*(1+3*(-u i+2*v i))) :=
      Finset.prod_congr rfl localCube
    _ = _ := by rw [Finset.prod_mul_distrib, prod_three_corrections]

end Syxtek.CohenLenstra
