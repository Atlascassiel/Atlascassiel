import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Index

/-! Cardinality certificates for subgroups proposed from quadratic forms. -/

namespace Syxtek.CohenLenstra.PrimitiveIdealClassCertificates

variable {A : Type*} [Group A]

theorem index_lt_of_counts (H : Subgroup A) {lower upper k : ℕ}
    (hl : lower ≤ Nat.card H) (hu : Nat.card A ≤ upper) (gap : upper < k * lower) :
    H.index < k := by
  exact Nat.lt_of_mul_lt_mul_right (calc
    H.index * Nat.card H = Nat.card A := H.index_mul_card
    _ ≤ upper := hu
    _ < k * lower := gap
    _ ≤ k * Nat.card H := Nat.mul_le_mul_left k hl)

theorem whole_group_of_counts [Finite A] (H : Subgroup A) {lower upper : ℕ}
    (hl : lower ≤ Nat.card H) (hu : Nat.card A ≤ upper) (gap : upper < 2 * lower) :
    H = ⊤ := by
  exact Classical.byContradiction fun h =>
    (Nat.not_le_of_gt (index_lt_of_counts H hl hu gap)) (H.one_lt_index_of_ne_top h)

theorem excludes_index_divisor [Finite A] (H : Subgroup A) {lower upper p : ℕ}
    (hl : lower ≤ Nat.card H) (hu : Nat.card A ≤ upper) (gap : upper < p * lower) :
    ¬ p ∣ H.index := by
  exact fun hd => (Nat.not_le_of_gt (index_lt_of_counts H hl hu gap))
    (Nat.le_of_dvd (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) hd)

theorem full_test_iff_certified_witness [Finite A] (test : Subgroup A → Prop) {upper : ℕ}
    (hu : Nat.card A ≤ upper) (tight : upper < 2 * Nat.card A) :
    test ⊤ ↔ ∃ H : Subgroup A, test H ∧ upper < 2 * Nat.card H := by
  exact ⟨fun h => ⟨⊤, h, (Subgroup.card_top (G := A)).symm ▸ tight⟩,
    fun ⟨H, h, gap⟩ => (whole_group_of_counts H le_rfl hu gap) ▸ h⟩

end Syxtek.CohenLenstra.PrimitiveIdealClassCertificates
