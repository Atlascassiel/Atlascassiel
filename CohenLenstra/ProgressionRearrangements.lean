import Mathlib.Tactic

/-! Counting identities for alternative cubic marks with fixed cell totals. -/
namespace Syxtek.CohenLenstra.ProgressionRearrangements

theorem packed_marks (A b : ℕ) : b * (A / b) + A % b = A := Nat.div_add_mod A b

theorem enough_field_sites (A b F : ℕ) (hb : 0 < b) (cap : A ≤ F) :
    A / b + A % b ≤ F := by
  have bound : A / b ≤ b * (A / b) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (A / b) (show 1 ≤ b from hb)
  have eq := packed_marks A b
  omega

/-- Every heavy site contributes b(b−1) ordered pairs and each leftover single contributes zero. -/
theorem packed_ordered_pairs (A b : ℕ) :
    A / b * (b*(b-1)) = (b-1) * (A - A % b) := by
  have sub : A - A % b = b * (A / b) := by
    have h := packed_marks A b
    omega
  rw [sub]
  ring

/-- Separates the two progression errors from interpolation of the secondary term. -/
theorem partial_cell_error (partialMarks allMarks partialFields allFields
    partialSecondary allSecondary share : ℝ) (h : partialFields = share*allFields) :
    partialMarks-share*allMarks =
      (partialMarks-partialFields/2-partialSecondary) -
        share*(allMarks-allFields/2-allSecondary) + (partialSecondary-share*allSecondary) := by
  rw [h]
  ring

/-- The three target means for C3, C3² and C9 leave different masses at the trivial group. -/
theorem equal_three_moments (b : ℚ) (hb : 2 ≤ b) :
    let heavy := 1 / (4*b*(b-1))
    let nine : ℚ := 1/6
    let simple := 1/2 - b*heavy - nine
    let empty := 1 - simple - nine - heavy
    (2*simple + 2*nine + 2*b*heavy = 1) ∧
    (4*b*(b-1)*heavy = 1) ∧ (6*nine = 1) ∧ (empty = 1/2 + 1/(4*b)) := by
  dsimp only
  have h0 : b ≠ 0 := by linarith
  have h1 : b-1 ≠ 0 := by linarith
  constructor
  · ring
  constructor
  · field_simp
  constructor
  · norm_num
  · field_simp
    ring

end Syxtek.CohenLenstra.ProgressionRearrangements
