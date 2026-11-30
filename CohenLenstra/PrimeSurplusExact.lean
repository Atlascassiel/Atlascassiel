import CohenLenstra.OrderAndShape
import CohenLenstra.PrimeSurplus

/-! # The pointwise odd-prime bound for the exact trivial Sylow target -/

namespace Syxtek.CohenLenstra

open CohenLenstraHeuristics
open scoped BigOperators Classical NumberField
open OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1

theorem trivial_sylow_iff_prime_not_dvd (p : ℕ) [Fact p.Prime] (d : ℤ)
    [Fact (Squarefree d)] [Fact (d ≠ 1)] :
    HasQuadPSylowIso p Unit d ↔ ¬ p ∣ Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) := by
  let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
  have hn : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have hv : (Nat.card A).factorization p = 0 ↔ ¬ p ∣ Nat.card A := by
    rw [Nat.factorization_eq_zero_iff]
    have hp := (Fact.out : p.Prime)
    tauto
  constructor
  · intro h
    obtain ⟨_, _, val⟩ := valuation_of_iso h
    exact hv.mp (by simpa [A] using val)
  · intro h
    have unitGroup : IsPGroup p Unit := fun x => ⟨0, Subsingleton.elim _ _⟩
    apply iso_of_small_order unitGroup (Or.inl (by simp)) (Fact.out : Squarefree d) (Fact.out : d ≠ 1)
    simpa [A] using hv.mpr h

theorem exact_trivial_prime_weight_surplus (S : Finset ℕ) (d : ℤ)
    [Fact (Squarefree d)] [Fact (d ≠ 1)] (g : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hg : 2^g ∣ Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))) :
    (∑ p ∈ S, Real.log p * (1 - cohenLenstraWeight p 0 Unit)) -
      Real.log (Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0)))) + g * Real.log 2 ≤
      ∑ p ∈ S, Real.log p * ((if HasQuadPSylowIso p Unit d then 1 else 0) -
        cohenLenstraWeight p 0 Unit) := by
  apply (trivial_prime_weight_surplus S _ g Nat.card_pos hS hg
    (fun p => cohenLenstraWeight p 0 Unit)).trans_eq
  apply Finset.sum_congr rfl
  intro p hp
  let _ : Fact p.Prime := ⟨(hS p hp).1⟩
  rw [trivial_sylow_iff_prime_not_dvd]
  by_cases hd : p ∣ Nat.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))) <;> simp_all

end Syxtek.CohenLenstra
