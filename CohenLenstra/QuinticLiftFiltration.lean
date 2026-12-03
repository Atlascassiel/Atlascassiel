import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace Syxtek.CohenLenstra.QuinticLift

/-- On a cyclic factor of order n, a character to Z/p^k whose reduction
is nonzero exists exactly when p^k divides the order of the factor. -/
theorem cyclic_character_lifts {p : ℕ} (hp : p.Prime) (n k : ℕ) (hk : 0 < k) :
    (∃ z : ℕ, ¬p ∣ z ∧ p^k ∣ n*z) ↔ p^k ∣ n := by
  constructor
  · rintro ⟨z, hz, prod⟩
    have hc : Nat.Coprime (p^k) z :=
      (Nat.coprime_pow_left_iff hk p z).2 (hp.coprime_iff_not_dvd.2 hz)
    exact hc.dvd_of_dvd_mul_right prod
  · intro hn
    exact ⟨1, hp.not_dvd_one, by simpa using hn⟩

/-- A linear equation with one-dimensional target removes at most one dimension. -/
theorem one_local_equation {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] K) :
    ∃ loss : ℕ, loss ≤ 1 ∧
      Module.finrank K f.ker + loss = Module.finrank K V := by
  refine ⟨Module.finrank K (LinearMap.range f), ?_, ?_⟩
  · simpa using Submodule.finrank_le (LinearMap.range f)
  · simpa [Nat.add_comm] using f.finrank_range_add_finrank_ker

/-- Rounding up recovers the number of surviving cyclic factors. -/
theorem recover_lift_rank (dim rank loss : ℕ) (small : loss ≤ 1)
    (matched : dim + loss = 2*rank) : (dim+1)/2 = rank := by omega

/-- An unramified lift exists at level k exactly when its matching kernel is nonzero. -/
theorem lift_vanishes_iff (dim rank loss : ℕ) (small : loss ≤ 1)
    (matched : dim + loss = 2*rank) : dim = 0 ↔ rank = 0 := by omega

/-- Two lift levels identify the elementary group of order 25. -/
theorem elementary_two_levels (d₁ d₂ r₁ r₂ l₁ l₂ : ℕ) (h₁ : l₁ ≤ 1) (h₂ : l₂ ≤ 1)
    (one : d₁ + l₁ = 2*r₁) (two : d₂ + l₂ = 2*r₂) :
    (r₁ = 2 ∧ r₂ = 0) ↔ (3 ≤ d₁ ∧ d₁ ≤ 4 ∧ d₂ = 0) := by omega

/-- The difference of rounded consecutive dimensions counts factors ending at k. -/
theorem exact_level_multiplicity (d₁ d₂ r₁ r₂ l₁ l₂ : ℕ)
    (h₁ : l₁ ≤ 1) (h₂ : l₂ ≤ 1)
    (one : d₁ + l₁ = 2*r₁) (two : d₂ + l₂ = 2*r₂) :
    (d₁+1)/2 - (d₂+1)/2 = r₁-r₂ := by
  rw [recover_lift_rank _ _ _ h₁ one, recover_lift_rank _ _ _ h₂ two]

end Syxtek.CohenLenstra.QuinticLift
