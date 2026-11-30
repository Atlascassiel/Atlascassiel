import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-! # A finite bound for the simultaneous trivial-Sylow tests at odd primes -/

namespace Syxtek.CohenLenstra

open scoped BigOperators Classical

theorem odd_prime_log_sum_le (S : Finset ℕ) (h g : ℕ) (hh : 0 < h)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hg : 2 ^ g ∣ h) :
    (∑ p ∈ S, if p ∣ h then Real.log p else 0) + g * Real.log 2 ≤ Real.log h := by
  let T := S.filter fun p => p ∣ h
  have sub : T ⊆ h.primeFactors := by
    intro p hp
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hS p hs).1, hd, hh.ne'⟩
  have divides : (∏ p ∈ T, p) ∣ h :=
    (Finset.prod_dvd_prod_of_subset T h.primeFactors id sub).trans h.prod_primeFactors_dvd
  have cop : Nat.Coprime 2 (∏ p ∈ T, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨pr, hn⟩ := hS p (Finset.mem_filter.mp hp).1
    exact (Nat.coprime_primes Nat.prime_two pr).mpr hn.symm
  have pos (p : ℕ) (hp : p ∈ T) : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp (sub hp)).1.pos
  have pp : 0 < ∏ p ∈ T, (p : ℝ) := Finset.prod_pos pos
  have bound := Nat.le_of_dvd hh ((cop.pow_left g).mul_dvd_of_dvd_of_dvd hg divides)
  have castBound : ((2^g * (∏ p ∈ T, p) : ℕ) : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast bound
  have realBound : (2 : ℝ)^g * (∏ p ∈ T, (p : ℝ)) ≤ h := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod] using castBound
  have logarithm := Real.log_le_log (mul_pos (by positivity) pp) realBound
  rw [Real.log_mul (by positivity) pp.ne', Real.log_pow, Real.log_prod (fun p hp => (pos p hp).ne')] at logarithm
  simpa only [T, Finset.sum_filter, add_comm] using logarithm

theorem trivial_prime_weight_surplus (S : Finset ℕ) (h g : ℕ) (hh : 0 < h)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hg : 2 ^ g ∣ h) (w : ℕ → ℝ) :
    (∑ p ∈ S, Real.log p * (1 - w p)) - Real.log h + g * Real.log 2 ≤
      ∑ p ∈ S, Real.log p * ((if p ∣ h then 0 else 1) - w p) := by
  have count := odd_prime_log_sum_le S h g hh hS hg
  have split : (∑ p ∈ S, Real.log p * (1 - w p)) =
      (∑ p ∈ S, Real.log p * ((if p ∣ h then 0 else 1) - w p)) +
        ∑ p ∈ S, if p ∣ h then Real.log p else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p ∣ h <;> simp [hp]
    ring
  linarith

end Syxtek.CohenLenstra
