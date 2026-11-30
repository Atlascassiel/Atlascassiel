import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

/-! # Which orders can be seen from the Sylow groups at primes through a cutoff -/

namespace Syxtek.CohenLenstra

open scoped BigOperators

def visibleOrder (n y : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ y), p ^ n.factorization p

theorem visibleOrder_eq_or_gap (n y : ℕ) (hn : n ≠ 0) :
    visibleOrder n y = n ∨ (y + 1) * visibleOrder n y ≤ n := by
  let T := n.primeFactors.filter (fun p => ¬ p ≤ y)
  let rest := ∏ p ∈ T, p ^ n.factorization p
  have split : visibleOrder n y * rest = n :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ y)
      (fun p => p ^ n.factorization p)).trans (Nat.prod_primeFactors_pow_factorization hn).symm
  by_cases existsLarge : T.Nonempty
  · obtain ⟨p, hp⟩ := existsLarge
    obtain ⟨primeFactor, large⟩ := Finset.mem_filter.mp hp
    have exponent : n.factorization p ≠ 0 := by
      exact Finsupp.mem_support_iff.mp primeFactor
    have divides : p ∣ rest :=
      (dvd_pow_self p exponent).trans (Finset.dvd_prod_of_mem _ hp)
    have positive : 0 < rest := by
      by_contra! hz
      have h0 : rest = 0 := Nat.eq_zero_of_le_zero hz
      simp [h0, hn.symm] at split
    have cutoff : y + 1 ≤ rest := (Nat.lt_of_not_ge large).trans_le (Nat.le_of_dvd positive divides)
    right
    calc
      (y + 1) * visibleOrder n y ≤ rest * visibleOrder n y := Nat.mul_le_mul_right _ cutoff
      _ = n := (Nat.mul_comm ..).trans split
  · left
    have empty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp existsLarge
    simpa [rest, empty] using split

end Syxtek.CohenLenstra
