import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! Every quotient of prime order with nontrivial kernel gives an index-p-squared
subgroup inside that kernel. This bounds the error in counting groups of exact
prime order by marks. -/

namespace Syxtek.CohenLenstra.RareClassQuotients

variable {A : Type*} [Group A] [Finite A] {p : ℕ}

theorem refine_prime_index (hp : p.Prime) (hA : IsPGroup p A) (K : Subgroup A)
    (hi : K.index = p) (hk : 1 < Nat.card K) :
    ∃ J : Subgroup A, J ≤ K ∧ J.index = p * p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := (hA.to_subgroup K).exists_card_eq
  cases n with
  | zero => simp_all
  | succ n =>
    have hle : p^n ≤ Nat.card K := hn ▸ Nat.pow_le_pow_right hp.pos (Nat.le_succ n)
    obtain ⟨J, hJK, hJ⟩ := Sylow.exists_subgroup_le_card_pow_prime_of_le_card hp hA hle
    have ep : J.index * p^n = p * p * p^n := calc
      _ = Nat.card A := hJ ▸ J.index_mul_card
      _ = K.index * Nat.card K := K.index_mul_card.symm
      _ = _ := by rw [hi, hn, pow_succ]; ring
    exact ⟨J, hJK, Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos n) ep⟩

abbrev PrimeIndex (A : Type*) [Group A] (p : ℕ) :=
  {K : Subgroup A // K.index = p}

abbrev TwoLevelFlag (A : Type*) [Group A] (p : ℕ) :=
  {z : Subgroup A × Subgroup A // z.1 ≤ z.2 ∧ z.1.index = p * p ∧ z.2.index = p}

/-- Outside the exact-order case, every marked index-p subgroup is counted
at least once by two-level subgroup flags. -/
theorem prime_index_le_flags (hp : p.Prime) (hA : IsPGroup p A) (size : Nat.card A ≠ p) :
    Nat.card (PrimeIndex A p) ≤ Nat.card (TwoLevelFlag A p) := by
  let top (z : TwoLevelFlag A p) : PrimeIndex A p := ⟨z.val.2, z.property.2.2⟩
  have onto : Function.Surjective top := by
    intro K
    have hk : 1 < Nat.card K.val := by
      by_contra! h
      have one : Nat.card K.val = 1 := Nat.le_antisymm h Nat.card_pos
      exact size (by simpa only [K.property, one, mul_one] using K.val.index_mul_card.symm)
    obtain ⟨J, hJK, hJ⟩ := refine_prime_index hp hA K.val K.property hk
    exact ⟨⟨(J,K.val), hJK, hJ, K.property⟩, rfl⟩
  exact Nat.card_le_card_of_surjective top onto

end Syxtek.CohenLenstra.RareClassQuotients
