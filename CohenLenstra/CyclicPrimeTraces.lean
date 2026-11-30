import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! Finite uniform moments of nested zero sets in abelian group quotients. -/

namespace Syxtek.CohenLenstra.CyclicPrimeTraces

open scoped BigOperators
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The mass supported on the zero set of a quotient map. -/
def hit (s : Finset α) (weight : ℚ) (x : α) : ℚ :=
  if x ∈ s then weight else 0

lemma sum_hit (s : Finset α) (weight : ℚ) :
    ∑ x : α, hit s weight x = (s.card : ℚ) * weight := by
  simp [hit, Finset.sum_ite_mem]

/-- A joint moment of any number of marks only needs the smallest zero set. -/
theorem nested_hit_sum {ι : Type*} [Fintype ι] (s : Finset α)
    (sets : ι → Finset α) (weights : ι → ℚ) (last : ℚ)
    (nested : ∀ i, s ⊆ sets i) :
    ∑ x : α, (∏ i, hit (sets i) (weights i) x) * hit s last x =
      (∏ i, weights i) * ((s.card : ℚ) * last) := by
  have point (x : α) : (∏ i, hit (sets i) (weights i) x) * hit s last x =
      (∏ i, weights i) * hit s last x := by
    by_cases hx : x ∈ s
    · simp [hit, hx, fun i => nested i hx]
    · simp [hit, hx]
  simp_rw [point]
  rw [← Finset.mul_sum, sum_hit]

/-- The centered third joint moment for three nested quotient zero sets. -/
theorem centered_triple_sum (s t u : Finset α) (a b c : ℚ)
    (ht : t ⊆ s) (hu : u ⊆ t)
    (ha : (s.card : ℚ) * a = Fintype.card α)
    (hb : (t.card : ℚ) * b = Fintype.card α)
    (hc : (u.card : ℚ) * c = Fintype.card α) :
    ∑ x : α, (hit s a x - 1) * (hit t b x - 1) * (hit u c x - 1) =
      (Fintype.card α : ℚ) * (a - 1) * (b - 2) := by
  have point (x : α) :
      (hit s a x - 1) * (hit t b x - 1) * (hit u c x - 1) =
        (a * b - a - b + 1) * hit u c x + (1 - a) * hit t b x + hit s a x - 1 := by
    by_cases hux : x ∈ u
    · simp [hit, hux, hu hux, ht (hu hux)]
      ring
    · by_cases htx : x ∈ t
      · simp [hit, hux, htx, ht htx]
        ring
      · simp [hit, hux, htx]
  simp_rw [point]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_hit, ha, hb, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end Syxtek.CohenLenstra.CyclicPrimeTraces
