module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-! Size limits for the sufficient cyclicity test from small quadratic ideals. -/

public section

namespace CohenLenstraWork.SmallIdealCyclicityLimit

/-- Even before the ideal congruence is imposed, the normalized pairs fit in a B by B box. -/
theorem normalized_pair_count_le_square (S : Finset (ℕ × ℕ)) (B : ℕ)
    (bounds : ∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ B ∧ z.2 < z.1) : S.card ≤ B^2 := by
  have subset : S ⊆ (Finset.Ico 1 (B+1)).product (Finset.range B) := by
    intro z hz
    obtain ⟨positive, upper, residue⟩ := bounds z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨positive, by omega⟩,
      Finset.mem_range.mpr (lt_of_lt_of_le residue upper)⟩
  simpa [Finset.card_product, pow_two] using Finset.card_le_card subset

/-- Success of this sufficient test forces the class number below a constant times q^(1/3). -/
theorem small_ideal_success_forces_cube_bound {B M q h p : ℕ} (hp : 3 ≤ p) (hB : 0 < B)
    (count : M ≤ B^2) (window : 4*B^(2*p) < q) (success : h < M*p^2) :
    4*h^3 < p^6*q := by
  have higher : B^6 ≤ B^(2*p) := Nat.pow_le_pow_right hB (by omega)
  calc
    4*h^3 < 4*(M*p^2)^3 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left success (by decide)) (by decide)
    _ = p^6*(4*M^3) := by ring
    _ ≤ p^6*(4*(B^2)^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left count 3))
    _ = p^6*(4*B^6) := by ring
    _ ≤ p^6*(4*B^(2*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ higher)
    _ < p^6*q := Nat.mul_lt_mul_of_pos_left window (pow_pos (by omega) _)

/-- An integer form of the cutoff, conditional on a lower bound on this field's class number. -/
theorem discriminant_bound_of_class_number_lower {q h p c : ℕ} (hc : 0 < c)
    (upper : 4*h^3 < p^6*q) (lower : q^5 ≤ (c*h)^12) : 256*q < (c*p^2)^12 := by
  have fourth := Nat.pow_lt_pow_left upper (by decide : 4 ≠ 0)
  have scaled : (256*q)*q^4 < (c*p^2)^12*q^4 := calc
    (256*q)*q^4 = 256*q^5 := by ring
    _ ≤ 256*(c*h)^12 := Nat.mul_le_mul_left _ lower
    _ = c^12*(4*h^3)^4 := by ring
    _ < c^12*(p^6*q)^4 := Nat.mul_lt_mul_of_pos_left fourth (pow_pos hc _)
    _ = (c*p^2)^12*q^4 := by ring
  exact lt_of_not_ge fun large => (not_lt_of_ge (Nat.mul_le_mul_right _ large)) scaled

end CohenLenstraWork.SmallIdealCyclicityLimit
